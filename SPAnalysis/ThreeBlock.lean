module
public import SPAnalysis.ThreeModes
import all SPAnalysis.ThreeModes
@[expose] public section


noncomputable section
open MeasureTheory Set Filter
open scoped BigOperators Topology RealInnerProductSpace NNReal

namespace SurveyPropagation.Fourier

theorem triad_norm (x y v : ℝ) : ‖triad x y v‖^2=2*x^2+y^2+2*v^2/3 := by
  rw [←real_inner_self_eq_norm_sq]
  simp only [triad,inner_add_left,inner_add_right,real_inner_smul_left,real_inner_smul_right,coordinate_inner]
  norm_num; ring

private theorem two_term (a b x y : ℝ) : (a*x+b*y)^2 ≤ (a^2+b^2)*(x^2+y^2) := by
  nlinarith only [sq_nonneg (a*y-b*x)]

def threeBound (z a b d : ℝ) : ℝ :=
  max ((z/2+z^2)*a) ((1/8+z/2)*(b+3*d/2)+z^2*b)

/-- The norm bound for the first three weighted coordinates of the genuine
damped operator. The two low mode integrals are on the full frequency line. -/
theorem three_weighted_columns (ρ : ℝ≥0) (w : Law) {z : ℝ}
    (hz : Real.exp (-(ρ:ℝ)*moment w 1) ≤ z) (u c : ℕ → ℝ) (u0 : ∀ i, 0 ≤ u i) (desc : u 2 ≤ u 1) :
    ‖∑ j ∈ Finset.range 3, c j • (Real.sqrt (u j) • attenuationMap ρ w (unitCoord j))‖^2 ≤
      threeBound z (u 0) (u 1) (u 2)*∑ j ∈ Finset.range 3, (c j)^2 := by
  let A := Real.sqrt (u 0)*Real.sqrt (1/2:ℝ)
  let B := Real.sqrt (u 1)
  let C := Real.sqrt (u 2)*Real.sqrt (3/2:ℝ)
  let x := A*c 0
  let y := B*c 1
  let v := C*c 2
  have a2 : A^2=u 0/2 := by dsimp [A]; rw [mul_pow,Real.sq_sqrt (u0 _),Real.sq_sqrt (by norm_num)]; ring
  have b2 : B^2=u 1 := Real.sq_sqrt (u0 _)
  have c2 : C^2=3*u 2/2 := by dsimp [C]; rw [mul_pow,Real.sq_sqrt (u0 _),Real.sq_sqrt (by norm_num)]; ring
  have hx : x^2=u 0*(c 0)^2/2 := by rw [show x=A*c 0 from rfl,mul_pow,a2]; ring
  have hy : y^2=u 1*(c 1)^2 := by rw [show y=B*c 1 from rfl,mul_pow,b2]
  have hv : v^2=(3*u 2/2)*(c 2)^2 := by rw [show v=C*c 2 from rfl,mul_pow,c2]
  have eqn : (∑ j ∈ Finset.range 3, c j • (Real.sqrt (u j) • attenuationMap ρ w (unitCoord j)))=
      attenuationMap ρ w (triad x y v) := by
    simp only [Finset.sum_range_succ,Finset.sum_range_zero,zero_add,unitCoord,triad,
      map_add,map_smul,smul_smul,x,y,v,A,B,C]
    norm_num
    congr 2 <;> ring
  have z0 := (Real.exp_pos _).le.trans hz
  let R := (u 1+3*u 2/2)*((c 1)^2+(c 2)^2)
  have plus : (y+v)^2 ≤ R := by simpa only [y,v,R,b2,c2] using two_term B C (c 1) (c 2)
  have half : (y+v/2)^2 ≤ R := by
    have p := two_term B (C/2) (c 1) (c 2)
    have hb : (C/2)^2 ≤ C^2 := by nlinarith only [sq_nonneg C]
    have h := mul_le_mul_of_nonneg_right (add_le_add_right hb (B^2)) (add_nonneg (sq_nonneg (c 1)) (sq_nonneg (c 2)))
    rw [b2,c2] at h
    rw [b2] at p
    exact (show (y+v/2)^2=(B*c 1+(C/2)*c 2)^2 by dsimp [y,v]; ring).le.trans (p.trans h)
  have g := low_mode_bound ρ w hz (triad x y v)
  rw [triad_norm,triad_mode_zero] at g
  have r1 := (triad_mode_one x y v).trans (add_le_add_right (div_le_div_of_nonneg_right half (by norm_num : (0:ℝ)≤2)) _)
  have r0 := div_le_div_of_nonneg_right plus (by norm_num : (0:ℝ)≤8)
  have po := add_le_add (add_le_add_right r0 (z^2*(2*x^2+y^2+2*v^2/3))) (mul_le_mul_of_nonneg_left r1 z0)
  have inc := mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right desc (sq_nonneg (c 2))) (sq_nonneg z)
  let L := threeBound z (u 0) (u 1) (u 2)
  have s1 := mul_le_mul_of_nonneg_right (le_max_left ((z/2+z^2)*u 0) ((1/8+z/2)*(u 1+3*u 2/2)+z^2*u 1)) (sq_nonneg (c 0))
  have s2 := mul_le_mul_of_nonneg_right (le_max_right ((z/2+z^2)*u 0) ((1/8+z/2)*(u 1+3*u 2/2)+z^2*u 1)) (add_nonneg (sq_nonneg (c 1)) (sq_nonneg (c 2)))
  rw [eqn]
  simp only [Finset.sum_range_succ,Finset.sum_range_zero,zero_add]
  apply g.trans
  apply po.trans
  rw [hx,hy,hv]
  change _ ≤ L*((c 0)^2+(c 1)^2+(c 2)^2)
  change _ ≤ L*(c 0)^2 at s1
  change _ ≤ L*((c 1)^2+(c 2)^2) at s2
  dsimp only [R]
  linarith only [inc,s1,s2]

end SurveyPropagation.Fourier
