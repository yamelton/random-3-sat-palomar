module
public import Bypass21.Grid
import all Bypass21.Grid
public import BypassHigh.GridBound
import all BypassHigh.GridBound
@[expose] public section


namespace Bypass21.Grid
open BypassHigh.Polynomial (rem shape mono nonneg shape_mono scaled)
open Set
noncomputable section
set_option maxHeartbeats 1800000
set_option maxRecDepth 8192

private theorem diag_series (y k : ℕ) :
    (k+1)*(k+2)*y^k = 2*BypassHigh.Polynomial.series y y k := by
  induction k with
  | zero => rfl
  | succ k ih =>
    rw [show BypassHigh.Polynomial.series y y (k+1) =
      y*BypassHigh.Polynomial.series y y k+(k+2)*y^(k+1) by rfl]
    calc
      _ = y*((k+1)*(k+2)*y^k) + 2*((k+2)*y^(k+1)) := by ring
      _ = _ := by rw [ih]; ring

theorem quick_eq (x y k : ℕ) : quick x y k = BypassHigh.Polynomial.series x y k := by
  by_cases h : x = y
  · subst x
    rw [quick,Nat.beq_refl,cond_true]
    change (k+1)*(k+2)*y^k/2 = _
    rw [diag_series,Nat.mul_div_cancel_left _ (by decide : 0 < 2)]
  have he : Nat.beq x y = false := Bool.eq_false_iff.mpr (fun z => h (Nat.beq_eq.mp z))
  let d := y-x+(x-y)
  have hd : 0 < d := by unfold d; omega
  have hd' : ((d:ℝ)^2) = ((y:ℝ)-x)^2 := by
    unfold d
    rcases le_total x y with hxy|hyx
    · rw [Nat.sub_eq_zero_of_le hxy,Nat.add_zero,Nat.cast_sub hxy]
    rw [Nat.sub_eq_zero_of_le hyx,Nat.zero_add,Nat.cast_sub hyx]
    ring
  have hi := BypassHigh.Polynomial.identity (x:ℝ) (y:ℝ) k
  have hs : rem (x:ℝ) (y:ℝ) k = (BypassHigh.Polynomial.series x y k:ℝ) := by
    simpa using scaled x y k (by norm_num : (0:ℝ) < 1)
  rw [← hd',hs] at hi
  have ha : y^(k+2)+(k+1)*x^(k+2) =
      (k+2)*x^(k+1)*y + d^2 * BypassHigh.Polynomial.series x y k := by
    have hu : (y:ℝ)^(k+2)+((k:ℝ)+1)*(x:ℝ)^(k+2) =
        ((k:ℝ)+2)*(x:ℝ)^(k+1)*y + (d:ℝ)^2 * BypassHigh.Polynomial.series x y k := by
      linear_combination hi
    exact_mod_cast hu
  rw [quick,he,cond_false]
  change (y^(k+2)+(k+1)*x^(k+2) - (k+2)*x^(k+1)*y)/d^2 = _
  rw [ha,Nat.add_sub_cancel_left,Nat.mul_div_cancel_left _ (pow_pos hd 2)]

theorem scaled_check {k l q n i j : ℕ} (hn : 0 < (n:ℝ)) (h : check k l q n i j = true) :
    let a := ((i:ℝ)+1)/n
    let b := ((j:ℝ)+1)/n
    let x := xg n i / (n:ℝ)^6
    let y := yg n j / (n:ℝ)^6
    a^5 * shape (a^2) b ^ 2 * (rem x y k * x^l) ≤ ((q:ℝ)/scale)*(a^2+2*b) := by
  have hw := Nat.ble_eq.mp h
  change (i+1)^5*(((i+1)^2)^2+(i+1)^2*(n*(j+1))+(n*(j+1))^2)^2*
    (quick (xg n i) (yg n j) k * (xg n i)^l) * scale ≤
      q*((i+1)^2+2*(n*(j+1)))*n^(11+6*(k+l)) at hw
  rw [quick_eq] at hw
  have he := (Nat.cast_le (α:=ℝ)).mpr hw
  push_cast at he
  rw [← scaled _ _ _ (by positivity : 0 < (n:ℝ)^6),pow_add,pow_mul,pow_add] at he
  have hh : 0 < (scale:ℝ) := by norm_num [scale]
  dsimp only [shape]
  rw [div_pow (xg n i : ℝ)]
  generalize (i:ℝ)+1 = A at he ⊢
  generalize (j:ℝ)+1 = B at he ⊢
  field_simp
  apply le_of_mul_le_mul_right _ (show 0 < ((n:ℝ)^6)^k by positivity)
  convert he using 1 <;> ring

private theorem x_le {a : ℝ} {n i : ℕ} (hn : 0 < (n:ℝ)) (hi : i < n) (h : (i:ℝ)/n ≤ a) :
    1-a^6 ≤ xg n i/(n:ℝ)^6 := by
  have he := pow_le_pow_left₀ (Nat.cast_nonneg i) ((div_le_iff₀ hn).mp h) 6
  rw [mul_pow] at he
  change 1-a^6 ≤ ((n^6-i^6:ℕ):ℝ)/(n:ℝ)^6
  rw [Nat.cast_sub (Nat.pow_le_pow_left hi.le _),le_div_iff₀ (by positivity)]
  push_cast
  linarith only [he]

private theorem y_le {b : ℝ} {n j : ℕ} (hn : 0 < (n:ℝ)) (hj : j < n) (h : (j:ℝ)/n ≤ b) :
    1-b^3 ≤ yg n j/(n:ℝ)^6 := by
  have he := pow_le_pow_left₀ (Nat.cast_nonneg j) ((div_le_iff₀ hn).mp h) 3
  rw [mul_pow] at he
  have hd : (n*j)^3 ≤ n^6 :=
    (Nat.pow_le_pow_left (Nat.mul_le_mul_left n hj.le) 3).trans_eq (by ring)
  change 1-b^3 ≤ ((n^6-(n*j)^3:ℕ):ℝ)/(n:ℝ)^6
  rw [Nat.cast_sub hd,le_div_iff₀ (by positivity)]
  push_cast
  linarith only [mul_le_mul_of_nonneg_left he (by positivity : 0 ≤ (n:ℝ)^3)]

def Covers (n i j : ℕ) (a b : ℝ) :=
  (i:ℝ) ≤ a*n ∧ a*n ≤ (i:ℝ)+1 ∧ (j:ℝ) ≤ b*n ∧ b*n ≤ (j:ℝ)+1

def Claim (k l q : ℕ) (a b : ℝ) :=
  a^5*shape (a^2) b ^ 2 * (rem (1-a^6) (1-b^3) k * (1-a^6)^l) ≤
    ((q:ℝ)/scale)*(a^2+2*b)

variable {a b : ℝ} {k l q n i j : ℕ}

theorem close (ha : a ∈ Icc (0:ℝ) 1) (hb : b ∈ Icc (0:ℝ) 1)
    (hi : i < n) (hj : j < n) (hbox : Covers n i j a b)
    (h : check k l q n i j = true) : Claim k l q a b := by
  have hn : 0 < (n:ℝ) := by exact_mod_cast (show 0 < n by omega)
  obtain ⟨hl,hu,hk,hv⟩ := hbox
  let A := ((i:ℝ)+1)/n
  let B := ((j:ℝ)+1)/n
  let r := rem (1-a^6) (1-b^3) k
  let s := rem (xg n i/(n:ℝ)^6) (yg n j/(n:ℝ)^6) k
  have hx := sub_nonneg.mpr (pow_le_one₀ ha.1 ha.2 (n:=6))
  have hy := sub_nonneg.mpr (pow_le_one₀ hb.1 hb.2 (n:=3))
  have hX := x_le hn hi ((div_le_iff₀ hn).mpr hl)
  have hY := y_le hn hj ((div_le_iff₀ hn).mpr hk)
  have hr : r ≤ s := mono hx hy hX hY _
  have hs : 0 ≤ s := (nonneg hx hy _).trans hr
  have ha' : a ≤ A := (le_div_iff₀ hn).mpr hu
  have hb' : b ≤ B := (le_div_iff₀ hn).mpr hv
  have hw := shape_mono (sq_nonneg a) hb.1 (pow_le_pow_left₀ ha.1 ha' 2) hb'
  have he : a^5*(r*(1-a^6)^l) ≤ A^5*(s*(xg n i/(n:ℝ)^6)^l) :=
    mul_le_mul (pow_le_pow_left₀ ha.1 ha' 5)
      (mul_le_mul hr (pow_le_pow_left₀ hx hX l) (pow_nonneg hx _) hs)
      (mul_nonneg (nonneg hx hy _) (pow_nonneg hx l)) (by unfold A; positivity)
  have hp := hb.1
  unfold Claim
  apply le_of_mul_le_mul_right _ (show 0 < A^2+2*B by unfold A B; positivity)
  calc
    _ = a^5*(r*(1-a^6)^l)*(shape (a^2) b ^ 2*(A^2+2*B)) := by unfold r;ring
    _ ≤ A^5*(s*(xg n i/(n:ℝ)^6)^l)*(shape (A^2) B ^ 2*(a^2+2*b)) :=
      mul_le_mul he hw (by unfold A B; positivity) (by unfold A; positivity)
    _ = A^5*shape (A^2) B ^ 2*(s*(xg n i/(n:ℝ)^6)^l)*(a^2+2*b) := by ring
    _ ≤ ((q:ℝ)/scale)*(A^2+2*B)*(a^2+2*b) :=
      mul_le_mul_of_nonneg_right (scaled_check hn h) (by positivity)
    _ = _ := by ring

private theorem split_walk (k l q n i j d : ℕ) :
    walk k l q (d+1) n i j =
      (check k l q n i j ||
        (walk k l q d (2*n) (2*i) (2*j) && walk k l q d (2*n) (2*i) (2*j+1) &&
          walk k l q d (2*n) (2*i+1) (2*j) && walk k l q d (2*n) (2*i+1) (2*j+1))) := by
  rfl

theorem on_box (ha : a ∈ Icc (0:ℝ) 1) (hb : b ∈ Icc (0:ℝ) 1) (d : ℕ)
    (hi : i < n) (hj : j < n) (hbox : Covers n i j a b)
    (h : walk k l q d n i j = true) : Claim k l q a b := by
  induction d generalizing n i j with
  | zero => exact close ha hb hi hj hbox h
  | succ d ih =>
    rw [split_walk] at h
    rcases Bool.or_eq_true_iff.mp h with h|h
    · exact close ha hb hi hj hbox h
    simp only [Bool.and_eq_true] at h
    obtain ⟨⟨⟨h₀,h₁⟩,h₂⟩,h₃⟩ := h
    obtain ⟨ha₀,ha₁,hb₀,hb₁⟩ := hbox
    rcases le_total (2*(a*n)) (2*(i:ℝ)+1) with hi'|hi' <;>
      rcases le_total (2*(b*n)) (2*(j:ℝ)+1) with hj'|hj'
    · apply ih (by omega) (by omega) _ h₀
      unfold Covers
      push_cast
      refine ⟨?_,?_,?_,?_⟩ <;> linarith
    · apply ih (by omega) (by omega) _ h₁
      unfold Covers
      push_cast
      refine ⟨?_,?_,?_,?_⟩ <;> linarith
    · apply ih (by omega) (by omega) _ h₂
      unfold Covers
      push_cast
      refine ⟨?_,?_,?_,?_⟩ <;> linarith
    · apply ih (by omega) (by omega) _ h₃
      unfold Covers
      push_cast
      refine ⟨?_,?_,?_,?_⟩ <;> linarith

theorem sound (ha : a ∈ Icc (0:ℝ) 1) (hb : b ∈ Icc (0:ℝ) 1) {d : ℕ}
    (h : certified d k l q = true) : Claim k l q a b :=
  on_box ha hb d (by decide : 0 < 1) (by decide : 0 < 1) (by simp [Covers,ha.1,ha.2,hb.1,hb.2]) h

#print axioms sound
end
end Bypass21.Grid
