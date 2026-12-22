module
public import SPAnalysis.OrbitProjectedTransform
import all SPAnalysis.OrbitProjectedTransform
public import SPAnalysis.OrbitMatricesSound
import all SPAnalysis.OrbitMatricesSound
@[expose] public section


noncomputable section
open SurveyPropagation SurveyPropagation.Fourier MeasureTheory Finset
namespace SPA.Global.Reference
open Grid ThreeBox

def nodeField (w : SurveyPropagation.Law) (i : ℕ) :=
  (∫ r, mark (Fourier.node (i/65) (((i%65:ℕ):ℝ)/8)) r ∂(w : Measure Message)).re-1

theorem field_range (w : SurveyPropagation.Law) (i : ℕ) : |nodeField w i|≤2 ∧ nodeField w i≤0 := by
  let n := i/65
  let t := ((i%65:ℕ):ℝ)/8
  let z := Fourier.node n t
  have bound := norm_integral_le_of_norm_le_const (μ:=(w:Measure Message)) (f:=mark z) (C:=1)
    (ae_of_all _ (fun p => norm_mode_le_one (z:=z) (show 0≤(n:ℝ)/2 by positivity)
      (⟨1-(p:ℝ),sub_pos.mpr p.2.2,sub_le_self _ p.2.1⟩ : Factor)))
  have h : |(∫ p,mark z p ∂(w:Measure Message)).re|≤1 :=
    (Complex.abs_re_le_norm _).trans (by simpa using bound)
  obtain ⟨a,b⟩ := abs_le.mp h
  change |(∫ p,mark z p ∂(w:Measure Message)).re-1|≤2 ∧ _
  change _ ∧ (∫ p,mark z p ∂(w:Measure Message)).re-1≤0
  rw [abs_le]; constructor
  · constructor <;> linarith
  · linarith

theorem projected_field {e : ℕ} (x : SurveyPropagation.Law) (fin : finiteInverse x)
    (i : ℕ) (hi : i < 1235) (m : OrbitMatrices) (checked : CheckedMatrices m) (T : ℝ)
    (tail : (SurveyPropagation.moment x 256)^(e+1)/2*
      (inverseMoment x-∑ h ∈ range 257,SurveyPropagation.moment x h)≤T) :
    let w := productLaw (e+2) (by omega) x
    |nodeField w i-(∑ r ∈ range 64,basisMatrix r i*sparse w r)|≤
      (∑ r ∈ range 64,curveMatrix r i*sparse w r)+value m.tail[i]!*T := by
  let n := i/65
  let j := i%65
  let t := (j:ℝ)/8
  let w := productLaw (e+2) (by omega) x
  have nn : n≤18 := by dsimp [n]; omega
  have jj : j≤64 := by dsimp [j]; omega
  have n0 : 0≤(n:ℝ)/2 := by positivity
  have tn : 0≤t := by dsimp [t]; positivity
  have t8 : t≤8 := by dsimp [t]; exact (div_le_iff₀ (by norm_num)).mpr (by exact_mod_cast jj)
  have n9 : (n:ℝ)/2≤9 := (div_le_iff₀ (by norm_num)).mpr (by exact_mod_cast nn)
  have coeffBound : ((n:ℝ)/2)^2+t^2≤2*256*((n:ℝ)/2+1)+1 := by
    nlinarith only [mul_nonneg n0 (sub_nonneg.mpr n9),pow_le_pow_left₀ tn t8 2,n0]
  have raw := finite_transform_error e n 256 t x fin coeffBound
  have h := (Complex.abs_re_le_norm _).trans raw
  simp only [Complex.sub_re,Complex.re_sum,Complex.mul_re,Complex.ofReal_re,Complex.ofReal_im,mul_zero,sub_zero] at h
  let term (a : ℕ) := (coefficient (Fourier.node n t) a).re*(SurveyPropagation.moment x a)^(e+2)
  have zer : term 0=1 := by simp [term,coefficient,SurveyPropagation.moment]
  have rect (l : ℕ) : term (l+1)=coef n j (l+1)*SurveyPropagation.moment w (l+1) := by rw [productLaw_moment]; rfl
  have exactHead : (∑ h ∈ range 257,term h)= (∑ j' ∈ range 256,coef n j (j'+1)*SurveyPropagation.moment w (j'+1))+1 := by
    rw [sum_range_succ' term 256,zer]; simp_rw [rect]
  change |(∫ r,mark (Fourier.node n t) r ∂(w:Measure Message)).re-(∑ h ∈ range 257,term h)|≤_ at h
  rw [exactHead] at h
  let P := ∑ j' ∈ range 256,coef n j (j'+1)*SurveyPropagation.moment w (j'+1)
  have e1 : |nodeField w i-P|≤value m.tail[i]!*T := by
    have h' : nodeField w i-P=(∫ r,mark (Fourier.node n t) r ∂(w:Measure Message)).re-(P+1) := by
      unfold nodeField; dsimp only [n,t,j]; ring
    rw [h']
    have pos := mul_nonneg (div_nonneg (pow_nonneg (moment_nonneg x 256) (e+1)) (by norm_num : (0:ℝ)≤2)) (sub_nonneg.mpr (moment_head_le_inverse x fin 257))
    exact h.trans (mul_le_mul (checked.tail i hi) tail pos ((norm_nonneg _).trans (checked.tail i hi)))
  have e2 := summed_sparse_error w i
  dsimp only
  exact (abs_sub_le _ P _).trans ((add_le_add e1 e2).trans_eq (add_comm _ _))

end SPA.Global.Reference
