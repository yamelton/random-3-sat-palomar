module
public import ThreeSat.Upper.Moments
import all ThreeSat.Upper.Moments
@[expose] public section


/-! Discrete interpolation. We compare d unary insertions with d independent
opportunities to insert a clause, each used with probability one third.
The telescoping argument uses commutation of insertions. -/

open OAI.DilutedSpinGlass Real
noncomputable section

namespace ThreeSat.Upper
variable {A : Type*} [Fintype A] {n : ℕ}

abbrev Observable (n : ℕ) := Background n → ℝ

def unary (T : Trial A) (R : FiniteLaw (Lit n)) (f : Observable n) : Observable n :=
  fun S => (offers T R).expect (fun e => f (insertCost (T.product e.1) (litBad e.2) S))

def step (R : FiniteLaw (Lit n)) (f : Observable n) : Observable n :=
  fun S => (1-1/3)*f S + (1/3)*(iid R 3).expect (fun l => f (insertCost 1 (clauseBad l) S))

theorem replace_one {a : ℝ} (ha : 0 ≤ a) (T : Trial A) (R : FiniteLaw (Lit n))
    (S : Background n) (hs : Valid S) :
    unary T R (potential a) S ≤ step R (potential a) S + (2/3)*T.clauseTerm a := by
  obtain ⟨Ω, hΩ, P, C, h⟩ := hs
  change S = mixture P C at h
  subst S
  unfold unary step
  have hw (e : Offer A n) :
      potential a (insertCost (T.product e.1) (litBad e.2) (mixture P C)) =
        potential a (mixture P C) + loss a (offerRisk T (tilt a P C) C e) :=
    gain a P C ha (T.product_unit _).1 (T.product_unit _).2 _
  have hc (l : Fin 3 → Lit n) :
      potential a (insertCost 1 (clauseBad l) (mixture P C)) =
        potential a (mixture P C) + loss a (risk (tilt a P C) C (clauseBad l)) := by
    rw [gain a P C ha zero_le_one le_rfl, one_mul]
  simp_rw [hw, hc, FiniteLaw.expect_add, FiniteLaw.expect_const]
  linarith only [insertion_comparison ha T R (tilt a P C) C]

theorem commute_steps (T : Trial A) (R : FiniteLaw (Lit n)) :
    Function.Commute (unary T R) (step R) := by
  intro f
  funext S
  unfold unary step
  rw [FiniteLaw.expect_add, FiniteLaw.expect_mul_left, FiniteLaw.expect_mul_left]
  congr 2
  rw [FiniteLaw.expect_comm]
  apply FiniteLaw.expect_congr
  intro l
  apply FiniteLaw.expect_congr
  intro e
  rw [insert_comm]

theorem unary_preserves (T : Trial A) (R : FiniteLaw (Lit n))
    (f g : Observable n) (c : ℝ) (h : ∀ S, Valid S → f S ≤ g S + c)
    (d : ℕ) (S : Background n) (hs : Valid S) :
    (unary T R)^[d] f S ≤ (unary T R)^[d] g S + c := by
  induction d generalizing S with
  | zero => exact h S hs
  | succ d ih =>
    rw [Function.iterate_succ_apply', Function.iterate_succ_apply']
    unfold unary
    rw [← (offers T R).expect_const c, ← FiniteLaw.expect_add]
    apply FiniteLaw.expect_mono
    intro e
    exact ih _ (hs.insert (T.product_unit _).1 (T.product_unit _).2 _)

theorem step_preserves (R : FiniteLaw (Lit n)) (f g : Observable n)
    (c : ℝ) (h : ∀ S, Valid S → f S ≤ g S + c)
    (S : Background n) (hs : Valid S) : step R f S ≤ step R g S + c := by
  have hh : (iid R 3).expect (fun l => f (insertCost 1 (clauseBad l) S)) ≤
      (iid R 3).expect (fun l => g (insertCost 1 (clauseBad l) S)) + c := by
    rw [← (iid R 3).expect_const c, ← FiniteLaw.expect_add]
    exact FiniteLaw.expect_mono _ fun _ => h _ (hs.insert zero_le_one le_rfl _)
  unfold step
  linarith only [h _ hs, hh]

/-- Comparison for every finite background and every number of insertions. -/
theorem interpolation {a : ℝ} (ha : 0 ≤ a) (T : Trial A) (R : FiniteLaw (Lit n))
    (d : ℕ) (S : Background n) (hs : Valid S) :
    (unary T R)^[d] (potential a) S ≤
      (step R)^[d] (potential a) S + d * ((2/3)*T.clauseTerm a) := by
  induction d generalizing S with
  | zero => simp
  | succ d ih =>
    rw [Function.iterate_succ_apply, Function.iterate_succ_apply' (step R)]
    have hu := unary_preserves T R _ _ _ (replace_one ha T R) d S hs
    have hc : (unary T R)^[d] (step R (potential a)) =
        step R ((unary T R)^[d] (potential a)) := (commute_steps T R).iterate_left d _
    rw [hc] at hu
    have he := step_preserves R _ _ _ ih S hs
    rw [Nat.cast_succ]
    linarith only [hu, he]

end ThreeSat.Upper
