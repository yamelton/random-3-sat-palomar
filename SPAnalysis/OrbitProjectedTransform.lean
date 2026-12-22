module
public import SPAnalysis.OrbitBasis
import all SPAnalysis.OrbitBasis
public import SPAnalysis.OrbitInputCoordinates
import all SPAnalysis.OrbitInputCoordinates
@[expose] public section


noncomputable section
open SurveyPropagation SurveyPropagation.Fourier MeasureTheory Finset
namespace SPA.Global.Reference
open ThreeBox Grid
set_option maxRecDepth 8000

def sparse (w : SurveyPropagation.Law) (r : ℕ) := SurveyPropagation.moment w (orders[r]!)

theorem basis_sum (s : Interp) (a : ℝ) (M : ℕ → ℝ) (sl : s.l < 64) (su : s.u < 64) :
    (∑ r ∈ range 64,basis s a r*M r)= if s.l=s.u then a*M s.l else
      (a/s.length*s.fromLeft)*M s.l+(a/s.length*s.fromRight)*M s.u := by
  by_cases h : s.l=s.u
  · simp only [basis,if_pos h,ite_mul,zero_mul]
    simp [Finset.mem_range,sl,eq_comm]
  · let L := a/s.length*s.fromLeft
    let U := a/s.length*s.fromRight
    have term (r : ℕ) : basis s a r*M r=(if r=s.l then L*M r else 0)+(if r=s.u then U*M r else 0) := by
      by_cases l : r=s.l
      · subst r; simp [basis,h,L]
      · by_cases u : r=s.u
        · subst r; simp [basis,h,U,Ne.symm h]
        · simp [basis,h,l,u,Ne.symm l,Ne.symm u]
    simp only [term,sum_add_distrib,if_neg h]; simp [Finset.mem_range,sl,su,L,U]

theorem curve_sum (j : ℕ) (s : Interp) (a : ℝ) (M : ℕ → ℝ) (sp : s.prior < 64) :
    (∑ r ∈ range 64,curve (j+1) s a r*M r)=if s.l=s.u then 0 else
      |a| * (curvatureRatio orders[s.l]! (j+1) orders[s.u]! orders[s.prior]!:ℝ)*M s.prior := by
  by_cases h : s.l=s.u
  · simp [curve,h]
  · have hc (r : ℕ) : (s.l≠s.u ∧ s.prior=r) ↔ r=s.prior := ⟨fun q => q.2.symm,fun q => ⟨h,q.symm⟩⟩
    simp only [if_neg h,curve,hc,ite_mul,zero_mul]
    simp [mem_range,sp]

theorem sparse_linear_error (w : SurveyPropagation.Law) (j : ℕ) (hj : j<256) (a : ℝ) :
    |a*SurveyPropagation.moment w (j+1)-(∑ r ∈ range 64,basis segments[j]! a r*sparse w r)|≤
      ∑ r ∈ range 64,curve (j+1) segments[j]! a r*sparse w r := by
  let s := segments[j]!
  let l := orders[s.l]!
  let u := orders[s.u]!
  let p := orders[s.prior]!
  let h := j+1
  have ⟨il,iu,ip,data⟩ := segment_data j hj
  rw [basis_sum _ _ _ il iu,curve_sum _ _ _ _ ip]
  change |a*SurveyPropagation.moment w h-(if s.l=s.u then _ else _)| ≤ (if s.l=s.u then _ else _)
  by_cases same : s.l=s.u
  · rw [if_pos same,if_pos same]
    rw [if_pos same] at data
    change l=h at data
    change |a*SurveyPropagation.moment w h-a*SurveyPropagation.moment w l|≤0
    simp only [data,sub_self,abs_zero,le_refl]
  · change (if s.l=s.u then _ else _) at data
    rw [if_neg same] at data ⊢
    rw [if_neg same]
    obtain ⟨pl,lh,hu,A,B,D,_⟩ := data
    have lo : l<h := lh
    have hi : h<u := hu
    have P : p<l := pl
    let d := (s.length:ℝ)
    have dd : d=(u:ℝ)-l := by change (s.length:ℝ)=_; rw [D,Nat.cast_sub (lo.trans hi).le]
    have d0 : 0<d := dd ▸ sub_pos.mpr (by exact_mod_cast lo.trans hi)
    have A' : (s.fromLeft:ℝ)=(u:ℝ)-h := by rw [A,Nat.cast_sub hi.le]
    have B' : (s.fromRight:ℝ)=(h:ℝ)-l := by rw [B,Nat.cast_sub lo.le]
    let V := ((s.fromLeft:ℝ)*SurveyPropagation.moment w l+(s.fromRight:ℝ)*SurveyPropagation.moment w u)/d
    let C : ℝ := curvatureRatio l h u p
    have Vd : V*d=((u:ℝ)-h)*SurveyPropagation.moment w l+((h:ℝ)-l)*SurveyPropagation.moment w u := by
      dsimp only [V]; rw [div_mul_cancel₀ _ d0.ne',A',B']
    have Cd : d*C=d*((h:ℝ)-l)*((u:ℝ)-h)/(2*((l:ℝ)-p)^2) := by
      simp only [C,curvatureRatio,Rat.cast_div,Rat.cast_mul,Rat.cast_sub,Rat.cast_natCast,Rat.cast_pow,Rat.cast_ofNat]; ring
    obtain ⟨belowSec,to'⟩ := moment_secant w P lo.le hi.le (lo.trans hi)
    rw [←Vd,←dd] at belowSec to'
    rw [←Cd] at to'
    have lower : SurveyPropagation.moment w h≤V := by
      apply (mul_le_mul_iff_left₀ d0).mp; linarith only [belowSec]
    have upper : V-SurveyPropagation.moment w h≤C*SurveyPropagation.moment w p := by
      apply (mul_le_mul_iff_left₀ d0).mp; linarith only [to']
    have comb : a/(s.length:ℝ)*s.fromLeft*sparse w s.l+a/s.length*s.fromRight*sparse w s.u=a*V := by
      dsimp only [V,d,sparse,l,u]; ring
    rw [comb,←mul_sub,abs_mul,abs_of_nonpos (sub_nonpos.mpr lower)]
    change _≤|a| * C*SurveyPropagation.moment w p
    rw [neg_sub,mul_assoc]
    exact mul_le_mul_of_nonneg_left upper (abs_nonneg _)

theorem summed_sparse_error (w : SurveyPropagation.Law) (i : ℕ) :
    |(∑ j ∈ range 256,coef (i/65) (i%65) (j+1)*SurveyPropagation.moment w (j+1))-
      (∑ r ∈ range 64,basisMatrix r i*sparse w r)|≤∑ r ∈ range 64,curveMatrix r i*sparse w r := by
  simp only [basisMatrix,curveMatrix,Finset.sum_mul]
  rw [Finset.sum_comm (f:=fun r j => basis segments[j]! _ r*sparse w r),
    Finset.sum_comm (f:=fun r j => curve (j+1) segments[j]! _ r*sparse w r),←Finset.sum_sub_distrib]
  exact (Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum (fun j hj => sparse_linear_error w j (mem_range.mp hj) _))

end SPA.Global.Reference
