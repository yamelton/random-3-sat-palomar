module
public import ThreeSat.Curvature.Moments
import all ThreeSat.Curvature.Moments
@[expose] public section


/-! The exact second-order remainder for a monomial has nonnegative
coefficients. The recursive form permits a direct check on rational boxes. -/
namespace BypassHigh.Polynomial
open Set ThreeSat
noncomputable section
set_option maxHeartbeats 1500000
set_option maxRecDepth 8192

def rem (x y : ℝ) : ℕ → ℝ
  | 0 => 1
  | i+1 => y*rem x y i+((i:ℝ)+2)*x^(i+1)

theorem identity (x y : ℝ) (i : ℕ) :
    y^(i+2) - x^(i+2) - ((i:ℝ)+2)*x^(i+1)*(y-x) =
      (y-x)^2 * rem x y i := by
  induction i with
  | zero => norm_num [rem]; ring
  | succ i ih =>
    rw [rem]
    push_cast
    simp only [pow_succ] at ih ⊢
    linear_combination y * ih

theorem nonneg {x y : ℝ} (hx : 0 ≤ x) (hy : 0 ≤ y) (i : ℕ) : 0 ≤ rem x y i := by
  induction i with
  | zero => exact zero_le_one
  | succ i ih => rw [rem]; positivity

theorem mono {x y X Y : ℝ} (hx : 0 ≤ x) (hy : 0 ≤ y) (hu : x ≤ X) (hv : y ≤ Y)
    (i : ℕ) : rem x y i ≤ rem X Y i := by
  induction i with
  | zero => exact le_rfl
  | succ i ih =>
    rw [rem,rem]
    have := nonneg hx hy i
    have := nonneg (hx.trans hu) (hy.trans hv) i
    gcongr <;> exact hy.trans hv

def shape (u v : ℝ) := u^2+u*v+v^2

theorem shape_mono {u v U V : ℝ} (hu : 0 ≤ u) (hv : 0 ≤ v) (ha : u ≤ U) (hb : v ≤ V) :
    shape u v ^ 2 * (U+2*V) ≤ shape U V ^ 2 * (u+2*v) := by
  obtain ⟨a,ha,rfl⟩ := le_iff_exists_nonneg_add.mp ha
  obtain ⟨b,hb,rfl⟩ := le_iff_exists_nonneg_add.mp hb
  apply sub_nonneg.mp
  unfold shape
  ring_nf
  positivity

theorem split {x : ℝ} (hx : x ∈ Icc (0:ℝ) 1) :
    ∃ i : ℕ, i < 50 ∧ (i:ℝ)/50 ≤ x ∧ x ≤ ((i:ℝ)+1)/50 := by
  rcases le_or_gt 49 (x*50) with h|h
  · exact ⟨49,by decide,by norm_num;linarith,by norm_num;linarith only [hx.2]⟩
  let i := ⌊x*50⌋₊
  have he : (i:ℝ) ≤ x*50 := Nat.floor_le (mul_nonneg hx.1 (by norm_num))
  have hg : x*50 < (i:ℝ)+1 := Nat.lt_floor_add_one _
  exact ⟨i,by exact_mod_cast (show (i:ℝ)<50 by linarith),by linarith,by linarith⟩

end
end BypassHigh.Polynomial
