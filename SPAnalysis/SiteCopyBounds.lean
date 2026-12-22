module
public import SPAnalysis.SiteTransform
import all SPAnalysis.SiteTransform
@[expose] public section


noncomputable section
open scoped BigOperators
namespace SurveyPropagation.Fourier

private theorem decay_abs (z : ℝ) : Real.exp (|z|/2) ≤ 3/2*Real.cosh z := by
  have e := Real.exp_pos (-|z|)
  have c := Real.cosh_eq |z|
  rw [Real.cosh_abs] at c
  have hsquare := sq_nonneg (Real.exp (|z|/2)-1)
  have pw : (Real.exp (|z|/2))^2=Real.exp |z| := by rw [sq,←Real.exp_add]; congr 1; ring
  nlinarith only [c,e,Real.one_le_cosh z,hsquare,pw]

private theorem cap_profile {V : ℝ} (v0 : 0≤V) (v1 : V≤1) (N : ℕ) (u : ℝ) :
    |∑ j ∈ Finset.range N,V^(j+1)*siteProfile j u| ≤ 2*Real.exp (-|u|/2) := by
  let a := (2*Real.cosh (u/2))⁻¹
  have a0 : 0≤a := by dsimp [a]; positivity
  have ah : a≤1/2 := by
    dsimp [a]; rw [inv_eq_one_div]; exact one_div_le_one_div_of_le (by norm_num)
      (by linarith only [Real.one_le_cosh (u/2)])
  have ae : a≤Real.exp (-|u|/2) := by
    rw [show -|u|/2=-(|u|/2) by ring,Real.exp_neg]
    apply inv_anti₀ (Real.exp_pos _)
    have h := Real.cosh_eq (|u|/2)
    rw [show |u|/2=|u/2| by rw [abs_div,abs_of_pos (two_pos : (0:ℝ)<2)],Real.cosh_abs] at h
    rw [show |u|/2=|u/2| by rw [abs_div,abs_of_pos (two_pos : (0:ℝ)<2)]]
    linarith only [h,Real.exp_pos (-|u/2|)]
  have each (j : ℕ) : |V^(j+1)*siteProfile j u| ≤ a*(1/2:ℝ)^j := by
    change |V^(j+1)*(a^(j+1)/((j:ℝ)+1))| ≤ _
    rw [abs_of_nonneg (by positivity : 0≤V^(j+1)*(a^(j+1)/((j:ℝ)+1)))]
    refine (mul_le_of_le_one_left (by positivity) (pow_le_one₀ v0 v1)).trans ?_
    refine (div_le_self (by positivity) (by linarith only [Nat.cast_nonneg (α:=ℝ) j])).trans ?_
    rw [pow_succ,mul_comm]; exact mul_le_mul_of_nonneg_left (pow_le_pow_left₀ a0 ah j) a0
  have hs := (hasSum_geometric_of_lt_one (r:=(1/2:ℝ)) (by norm_num) (by norm_num)).mul_left a
  have hi := hs.summable.sum_le_tsum (Finset.range N) (fun j _ => mul_nonneg a0 (by positivity))
  rw [hs.tsum_eq] at hi
  refine (Finset.abs_sum_le_sum_abs _ _).trans ((Finset.sum_le_sum (fun j _ => each j)).trans ?_)
  norm_num at hi; linarith

theorem site_copy_bound {V : ℝ} (v0 : 0≤V) (v1 : V≤1) (N : ℕ) (z u : ℝ) :
    |siteSpatialCopy z V N u| ≤ (5*Real.cosh z)*Real.exp (-|u|/2) := by
  let F := Real.cosh z
  let E := Real.exp (-|u|/2)
  have e0 : 0≤E := Real.exp_nonneg _
  have f0 : 1≤F := Real.one_le_cosh _
  let q (x : ℝ) := ∑ j ∈ Finset.range N,V^(j+1)*siteProfile j x
  have moved (v : ℝ) : Real.exp (-|u+v|/2) ≤ Real.exp (|v|/2)*E := by
    rw [←Real.exp_add]
    apply Real.exp_le_exp.mpr
    have tri : |u|≤|u+v|+|v| := by simpa using abs_sub (u+v) v
    linarith only [tri]
  have add := (cap_profile v0 v1 N (u+z)).trans (mul_le_mul_of_nonneg_left (moved z) (by norm_num : (0:ℝ)≤2))
  have sub := (cap_profile v0 v1 N (u-z)).trans (mul_le_mul_of_nonneg_left
    (by simpa only [abs_neg,sub_eq_add_neg] using moved (-z)) (by norm_num : (0:ℝ)≤2))
  have l := logcosh_copy u z
  have ec : Real.exp (-|u|)≤E := Real.exp_le_exp.mpr (by linarith only [abs_nonneg u])
  have ll := l.trans (mul_le_mul ec (show 1+Real.cosh z≤2*F by linarith only [f0])
    (by positivity) e0)
  have upper := mul_le_mul_of_nonneg_right (decay_abs z) e0
  have qbound := (abs_add_le (q (u+z)) (q (u-z))).trans (add_le_add add sub)
  have e : siteSpatialCopy z V N u=(logCoshCost (u+z)+logCoshCost (u-z))/2-logCoshCost u+
      (q (u+z)+q (u-z))/2 := by
    simp only [siteSpatialCopy,q,mul_div_assoc',mul_add,←Finset.sum_div,Finset.sum_add_distrib]
  rw [e]
  refine (abs_add_le _ _).trans ?_
  rw [abs_div,abs_of_pos (two_pos : (0:ℝ)<2)]
  dsimp only [F] at *
  linarith only [qbound,upper,ll]

/-- The total error from translated copies of the site potential, at
arbitrary physical amplitude and positive sampling period. -/
theorem site_spatial_copies {V P : ℝ} (v0 : 0≤V) (v1 : V≤1) (p : 0<P) (N : ℕ) (z : ℝ) :
    Summable (fun j : ℤ => siteSpatialCopy z V N (P*j)) ∧
    |(∑' j : ℤ, siteSpatialCopy z V N (P*j))-siteSpatialCopy z V N 0| ≤
      10*Real.cosh z/(Real.exp (P/2)-1) := by
  have v := translated_copies (by positivity) p (site_copy_bound v0 v1 N z) 0
  simpa only [zero_add,abs_zero,zero_div,Real.exp_zero,mul_one,show ∀ x : ℝ, 2*(5*x)=10*x by intros; ring] using v

end SurveyPropagation.Fourier
