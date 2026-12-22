module
public import ThreeSat.Stability.Model
import all ThreeSat.Stability.Model
@[expose] public section


/-! Interpretation of the finite expression evaluator. -/

namespace ThreeSat.Stability.Check

open ThreeSat.Numeric Plane Set
variable {s t : ℝ} {x y U V : Plane} {X Y A D : ℝ}

theorem one_ok (s t : ℝ) : Tracks s t one 1 := by
  simpa only [Int.cast_one] using! tracks_const s t 1

theorem g_ok (s t : ℝ) : Tracks s t g₀ γ := by
  simpa only [γ, Int.cast_ofNat] using! tracks_rat s t 7 25 (by decide)

theorem a_ok (s t : ℝ) : Tracks s t a₀ a := by
  simpa only [a, Int.cast_ofNat] using! tracks_rat s t 2 5 (by decide)

theorem dual_ok (r : Row) (hs : |s| ≤ 1) (ht : |t| ≤ 1)
    (hu : Tracks s t U A) (hv : Tracks s t V D) (hx : Tracks s t x X) :
    Tracks s t (dual r U V x) (r.value A D X) := by
  unfold dual Row.value
  repeat' first
    | assumption
    | apply tracks_const
    | apply Tracks.add
    | exact Tracks.mul (by assumption) (by assumption) hs ht
    | apply Tracks.mul _ _ hs ht

theorem power_ok (j : ℕ) (hs : |s| ≤ 1) (ht : |t| ≤ 1) (hx : Tracks s t x X) :
    Tracks s t (power x j) (X^j) := by
  induction j with
  | zero => rw [pow_zero]; exact one_ok s t
  | succ j ih => rw [pow_succ]; exact ih.mul hx hs ht

structure Recurrence (s t : ℝ) (u v w : ℝ) (j : ℕ) (z : Coefs) : Prop where
  pow : Tracks s t z.pow (u^j)
  plus : Tracks s t z.plus (term u v j)
  total : Tracks s t z.total (prefixSum u v j)
  minus : Tracks s t z.minus (term u w j)

theorem atOrder_ok (j : ℕ) (hs : |s| ≤ 1) (ht : |t| ≤ 1)
    (hu : Tracks s t U A) (hx : Tracks s t x X) (hy : Tracks s t y Y) :
    Recurrence s t A X Y j (atOrder U x y j) := by
  induction j with
  | zero =>
    exact ⟨by rw [pow_zero]; exact one_ok s t, one_ok s t, one_ok s t, one_ok s t⟩
  | succ j ih =>
    have hp := ih.pow.mul hu hs ht
    rw [← pow_succ] at hp
    have hk := hp.smul ↑(j+2:ℕ)
    rw [Int.cast_natCast] at hk
    have h₁ := (hx.mul ih.plus hs ht).add hk
    have h₂ := (hy.mul ih.minus hs ht).add hk
    exact ⟨hp,h₁,ih.total.add h₁,h₂⟩

def Fits (f : Plane → Plane → Plane) (p : ℝ → ℝ → ℝ) :=
  ∀ {s t : ℝ} {x y : Plane} {X Y : ℝ}, |s| ≤ 1 → |t| ≤ 1 →
    Tracks s t x X → Tracks s t y Y → X ∈ Icc (0:ℝ) 1 → Y ∈ Icc (0:ℝ) 1 →
    Tracks s t (f x y) (p X Y)

theorem i_ok (j : ℕ) : Fits (iCoef j) (B j) := by
  intro s t x y X Y hs ht hx hy hX hY
  have v : 1/2 ≤ 1-γ*Y := by unfold γ; linarith [hY.2]
  have z : 1/2 ≤ 1-γ*X := by unfold γ; linarith [hX.2]
  have h₀ := one_ok s t
  have hγ := g_ok s t
  have dv := h₀.sub (hγ.mul hy hs ht)
  have dz := h₀.sub (hγ.mul hx hs ht)
  have hx' := h₀.sub hx
  have hy' := h₀.sub hy
  have hd := (hx.add (hγ.mul (hx'.sub hy) hs ht)).quot dv hs ht v
  have he := ((h₀.sub hγ).mul hx hs ht).quot dz hs ht z
  have hcs := atOrder_ok j hs ht hx hd he
  have h1 := ((hx'.mul hx' hs ht).mul hy' hs ht).quot dv hs ht v
  have h2 := ((hx.mul hx hs ht).mul hx' hs ht).quot dz hs ht z
  exact (h1.mul hcs.total hs ht).add (h2.mul hcs.minus hs ht)

theorem j_ok (j : ℕ) : Fits (jCoef j) (C j) := by
  intro s t x y X Y hs ht hx hy hX _
  have v : 1/2 ≤ 1-a*X := by unfold a; linarith [hX.2]
  have ha := a_ok s t
  have dv := (one_ok s t).sub (ha.mul hx hs ht)
  have hf := ((one_ok s t).sub hx).sub hy
  have hc := (hy.add (ha.mul hf hs ht)).quot dv hs ht v
  exact (hf.quot dv hs ht v).mul (power_ok j hs ht hc) hs ht

end ThreeSat.Stability.Check
