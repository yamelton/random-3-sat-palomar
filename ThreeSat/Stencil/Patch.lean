module
public import ThreeSat.Stencil.Recover
import all ThreeSat.Stencil.Recover
@[expose] public section


/-! Sampling in logarithmic coordinates.  Near zero the radius is
halved to keep every integer power bounded in modulus by one. -/
open Set Filter Finset Real Metric
open scoped Classical Topology
noncomputable section

namespace ThreeSat.Stencil

open ThreeSat.Quadrature
set_option exponentiation.threshold 1024

structure Patch where
  a : ℝ
  r : ℝ
  ok : (0 ≤ a ∧ r=1/2) ∨ (1 ≤ a ∧ r=1)

namespace Patch
variable (p : Patch)
def atR (t : ℝ) := p.a + p.r * t
def atC (z : ℂ) := (p.a:ℂ) + (p.r:ℂ) * z

theorem real (t : ℝ) : p.atC t = p.atR t := by unfold atC atR; push_cast; rfl
@[fun_prop] theorem regular : Differentiable ℂ p.atC := by unfold atC; fun_prop

theorem narrow {z : ℂ} (hz : z ∈ closedBall (0:ℂ) 1) :
    (-1/2 ≤ (p.atC z).re ∧ |(p.atC z).im| ≤ 1/2) ∨
    (0 ≤ (p.atC z).re ∧ |(p.atC z).im| ≤ 1) := by
  have hd : ‖z‖ ≤ 1 := by simpa [mem_closedBall,dist_eq_norm] using hz
  have hi := (Complex.abs_im_le_norm z).trans hd
  have hr := (abs_le.mp ((Complex.abs_re_le_norm z).trans hd)).1
  simp only [atC,Complex.add_re,Complex.add_im,Complex.mul_re,Complex.mul_im,
    Complex.ofReal_re,Complex.ofReal_im,zero_mul,add_zero,sub_zero,zero_add,abs_mul]
  rcases p.ok with ⟨ha,h⟩|⟨ha,h⟩
  · left; rw [h]; norm_num; constructor <;> linarith
  · right; rw [h]; norm_num; constructor <;> linarith

theorem spans {z : ℂ} (hz : z ∈ closedBall (0:ℂ) 1) :
    -1/2 ≤ (p.atC z).re ∧ |(p.atC z).im| ≤ 1 := by
  rcases p.narrow hz with h|h <;> constructor <;> linarith

theorem corner {z : ℂ} (hz : z ∈ closedBall (0:ℂ) 1) :
    exp (-(p.atC z).re) ≤ 2*cos (-(p.atC z).im) := by
  rw [cos_neg]
  have hi := Real.one_sub_sq_div_two_le_cos (x:=(p.atC z).im)
  rcases p.narrow hz with ⟨ha,h⟩|⟨ha,h⟩
  · have hh := pow_le_pow_left₀ (abs_nonneg _) h 2
    rw [sq_abs] at hh
    refine (exp_le_exp.mpr (by linarith : -(p.atC z).re ≤ 1/2)).trans ?_
    have he : exp (1/2)^2 = exp 1 := by rw [sq,← exp_add]; norm_num
    nlinarith only [he,hi,hh,Real.exp_one_lt_d9]
  have hh := pow_le_pow_left₀ (abs_nonneg _) h 2
  rw [sq_abs] at hh
  linarith only [hi,hh,exp_le_one_iff.mpr (neg_nonpos.mpr ha)]

theorem disk {z : ℂ} (hz : z ∈ closedBall (0:ℂ) 1) :
    ‖1-Complex.exp (-p.atC z)‖ ≤ 1 := by
  let w := Complex.exp (-p.atC z)
  have he : ‖w‖ ^ 2 ≤ 2 * w.re := by
    unfold w
    rw [Complex.norm_exp,Complex.exp_re,Complex.neg_re,Complex.neg_im]
    linarith only [mul_le_mul_of_nonneg_left (p.corner hz) (exp_pos (-(p.atC z).re)).le]
  change ‖1-w‖ ≤ 1
  suffices hh : ‖1-w‖^2 ≤ 1 by nlinarith
  simp only [Complex.sq_norm,Complex.normSq_apply,Complex.sub_re,Complex.sub_im,
    Complex.one_re,Complex.one_im] at he ⊢
  linarith only [he]
end Patch

def count (T : ℕ) (wide : Bool) := (if wide then T*120 else 240)+size
def grid (wide : Bool) (k : ℕ) : ℝ :=
  if wide then 1+((k:ℝ)-31)/120 else ((k:ℝ)-31)/240

def OnGrid (T : ℕ) (P : ℝ → Prop) :=
  ∀ b k, k < count T b → P (grid b k)

theorem cover {T : ℕ} {u : ℝ} (hu : u ∈ Icc (0:ℝ) T) :
    ∃ (p : Patch) (x : ℝ), |x| ≤ 1/240 ∧ p.atR x = u ∧
      ∀ i ∈ range size, ∃ b k, k < count T b ∧ grid b k = p.atR (loc i) := by
  rcases le_total u 1 with h|h
  · let j := ⌊240*u⌋₊
    have hj : (j:ℝ) ≤ 240*u := Nat.floor_le (by linarith [hu.1])
    have hh : 240*u < (j:ℝ)+1 := Nat.lt_floor_add_one _
    let a : ℝ := ((j:ℝ)+1/2)/240
    let p : Patch := ⟨a,1/2,Or.inl ⟨by unfold a; positivity,rfl⟩⟩
    refine ⟨p,2*(u-a),?_,?_,fun i hi => ⟨false,j+i,?_,?_⟩⟩
    · rw [abs_le]; unfold a; constructor <;> linarith
    · change a+1/2*(2*(u-a)) = u; ring
    · have he : j ≤ 240 := by exact_mod_cast (show (j:ℝ) ≤ 240 by linarith)
      have := mem_range.mp hi
      simp only [count,Bool.false_eq_true,if_false]; omega
    · simp [grid,Patch.atR,p,a,loc,point]; ring
  let j := ⌊120*(u-1)⌋₊
  have hj : (j:ℝ) ≤ 120*(u-1) := Nat.floor_le (by linarith)
  have hh : 120*(u-1) < (j:ℝ)+1 := Nat.lt_floor_add_one _
  let a : ℝ := 1+((j:ℝ)+1/2)/120
  let p : Patch := ⟨a,1,Or.inr ⟨by unfold a; exact le_add_of_nonneg_right (by positivity),rfl⟩⟩
  refine ⟨p,u-a,?_,?_,fun i hi => ⟨true,j+i,?_,?_⟩⟩
  · rw [abs_le]; unfold a; constructor <;> linarith
  · change a+1*(u-a) = u; ring
  · have he : j ≤ T*120 := by exact_mod_cast (show (j:ℝ) ≤ T*120 by linarith [hu.2])
    have := mem_range.mp hi
    simp only [count,if_true]; omega
  · simp [grid,Patch.atR,p,a,loc,point]; ring

end ThreeSat.Stencil

