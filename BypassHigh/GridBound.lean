module
public import BypassHigh.Grid
import all BypassHigh.Grid
@[expose] public section


namespace BypassHigh.Polynomial
open Set
noncomputable section
set_option maxHeartbeats 1500000
set_option maxRecDepth 8192

theorem scaled (x y k : ℕ) {d : ℝ} (hd : 0 < d) :
    rem (x/d) (y/d) k*d^k = (series x y k : ℝ) := by
  induction k with
  | zero => simp [series,rem]
  | succ k ih =>
    rw [rem,show series x y (k+1)=y*series x y k+(k+2)*x^(k+1) by rfl]
    push_cast
    rw [← ih,div_pow,pow_succ]
    field_simp
    ring

theorem scaled_check {i j : ℕ} (hi : i < 50) (hj : j < 50) :
    let a := ((i:ℝ)+1)/50
    let b := ((j:ℝ)+1)/50
    a^5*shape (a^2) b ^ 2 * rem (xGrid i/(50:ℝ)^6) (yGrid j/(50:ℝ)^6) 19 ≤
      2*(a^2+2*b) := by
  have hw := Nat.ble_eq.mp (at_cell hi hj)
  change (i+1)^5*(((i+1)^2)^2+(i+1)^2*(50*(j+1))+(50*(j+1))^2)^2*
    series (xGrid i) (yGrid j) 19 ≤ 2*((i+1)^2+2*(50*(j+1)))*50^125 at hw
  have he := (Nat.cast_le (α:=ℝ)).mpr hw
  push_cast at he
  rw [← scaled _ _ _ (by positivity : 0 < (50:ℝ)^6)] at he
  dsimp only [shape]
  convert div_le_div_of_nonneg_right he (by positivity : 0 ≤ (50:ℝ)^127) using 1 <;> ring

theorem x_le {a : ℝ} {i : ℕ} (hi : i < 50) (h : i/50 ≤ a) :
    1-a^6 ≤ xGrid i/(50:ℝ)^6 := by
  have he := pow_le_pow_left₀ (by positivity) h 6
  have hd : i^6 ≤ 50^6 := Nat.pow_le_pow_left hi.le _
  change 1-a^6 ≤ ((50^6-i^6:ℕ):ℝ)/(50:ℝ)^6
  rw [Nat.cast_sub hd]
  push_cast
  linarith only [he]

theorem y_le {b : ℝ} {j : ℕ} (hj : j < 50) (h : j/50 ≤ b) :
    1-b^3 ≤ yGrid j/(50:ℝ)^6 := by
  have he := pow_le_pow_left₀ (by positivity) h 3
  have hd : (50*j)^3 ≤ 50^6 := by
    exact (Nat.pow_le_pow_left (Nat.mul_le_mul_left 50 hj.le) 3).trans_eq (by decide)
  change 1-b^3 ≤ ((50^6-(50*j)^3:ℕ):ℝ)/(50:ℝ)^6
  rw [Nat.cast_sub hd]
  push_cast
  linarith only [he]

theorem continuous_bound {a b : ℝ} (ha : a ∈ Icc (0:ℝ) 1) (hb : b ∈ Icc (0:ℝ) 1) :
    a^5*shape (a^2) b ^ 2 * rem (1-a^6) (1-b^3) 19 ≤ 2*(a^2+2*b) := by
  obtain ⟨i,hi,hl,hu⟩ := split ha
  obtain ⟨j,hj,hk,hv⟩ := split hb
  let A := ((i:ℝ)+1)/50
  let B := ((j:ℝ)+1)/50
  let r := rem (1-a^6) (1-b^3) 19
  let s := rem (xGrid i/(50:ℝ)^6) (yGrid j/(50:ℝ)^6) 19
  have hx := sub_nonneg.mpr (pow_le_one₀ ha.1 ha.2 (n:=6))
  have hy := sub_nonneg.mpr (pow_le_one₀ hb.1 hb.2 (n:=3))
  have hr : r ≤ s := mono hx hy (x_le hi hl) (y_le hj hk) _
  have hs : 0 ≤ s := (nonneg hx hy 19).trans hr
  have hw := shape_mono (sq_nonneg a) hb.1 (pow_le_pow_left₀ ha.1 hu 2) hv
  have he : a^5*r ≤ A^5*s := mul_le_mul (pow_le_pow_left₀ ha.1 hu 5) hr
    (nonneg hx hy 19) (by unfold A; positivity)
  have hn := hb.1
  apply le_of_mul_le_mul_right _ (show 0 < A^2+2*B by unfold A B; positivity)
  calc
    _ = a^5*r*(shape (a^2) b ^ 2*(A^2+2*B)) := by unfold r;ring
    _ ≤ A^5*s*(shape (A^2) B ^ 2*(a^2+2*b)) :=
      mul_le_mul he hw (by unfold A B; positivity) (by unfold A; positivity)
    _ = A^5*shape (A^2) B ^ 2*s*(a^2+2*b) := by ring
    _ ≤ 2*(A^2+2*B)*(a^2+2*b) := mul_le_mul_of_nonneg_right (scaled_check hi hj) (by positivity)
    _ = _ := by ring

#print axioms continuous_bound
end
end BypassHigh.Polynomial
