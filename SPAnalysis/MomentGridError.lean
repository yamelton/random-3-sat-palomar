module
public import SPAnalysis.ExpectedMesh
import all SPAnalysis.ExpectedMesh
@[expose] public section


noncomputable section
open MeasureTheory
open scoped BigOperators Topology NNReal
namespace SurveyPropagation.Fourier

def dampedMomentCell (ρ : ℝ≥0) (w : Law) (r N : ℕ) (t : ℝ) :=
  ∑ n ∈ Finset.range (N+1), ((r:ℝ)+1)/4*continuousMomentMode r n t*damping ρ w n t

def gridMoment (ρ : ℝ≥0) (w : Law) (r N : ℕ) (D : ℝ) :=
  1/2+(∑' j : ℤ, dampedMomentCell ρ w r N ((j:ℝ)/D))/D

/-- Error of the complete frequency mesh for a positive moment of the
actual update. The two terms are the discarded modes and the sum of
translated copies. At D=16 the spatial period is 32π. -/
theorem moment_grid_error (k : ℕ) (hk : 2<k) (α : ℝ≥0) (x : Law) (r N : ℕ) {D : ℝ}
    (d : 0<D) (hw : finiteInverse (productLaw (k-1) (by omega) x)) :
    let ρ := countRate k α
    let w := productLaw (k-1) (by omega) x
    |moment (update k hk α x) (r+1)-gridMoment ρ w r N D| ≤
      4*(Real.sqrt (1/2))^N*damping ρ w N 0+
      4*(((r:ℝ)+1)/2+7)*Real.exp ((ρ:ℝ)*∫ p, (p:ℝ)^2/(1-(p:ℝ)) ∂(w : Measure Message))/
        (Real.exp (Real.pi*D)-1) := by
  let ρ := countRate k α
  let w := productLaw (k-1) (by omega) x
  let P := 2*Real.pi*D
  let μ := (fields k hk α x : Measure (Factor × Factor))
  let C := fieldMomentCopy P (r+1) N
  let R := moment (update k hk α x) (r+1)
  let A (ab : Factor × Factor) := (∑' j : ℤ, C j ab)-C 0 ab
  have copies := field_moment_copies ρ w hw (period:=P) (by dsimp [P]; positivity) (r+1) N (by omega)
  have ai : Integrable A μ := copies.1
  have ci : Integrable (C 0) μ := by
    let ν := (signLaw ρ w : Measure Factor)
    let q (ab : Factor × Factor) := (radialPartial ab.1 ab.2 (r+1) N).re
    have i : Integrable q (ν.prod ν) := partial_integrable _ _ _
    have si : Integrable (fun ab : Factor × Factor => q ab.swap) (ν.prod ν) := i.swap
    refine (((i.add si).sub (integrable_const (1:ℝ))).div_const 2).congr ?_
    apply ae_of_all; intro ab
    simp only [C,fieldMomentCopy,Int.cast_zero,mul_zero,add_zero]
    exact (physical_spatial_moment ab.1 ab.2 (r+1) N).symm
  have decomp (ab : Factor × Factor) : (∑' j, C j ab)=C 0 ab+A ab := by dsimp [A]; ring
  have lhs := expected_moment_grid k hk α x r N d
  change (∫ ab, ∑' j, C j ab ∂μ)=_ at lhs
  simp_rw [decomp,integral_add ci ai] at lhs
  have g : gridMoment ρ w r N D=1/2+((∫ ab, C 0 ab ∂μ)+∫ ab, A ab ∂μ) :=
    congrArg (fun a : ℝ => 1/2+a) lhs.symm
  have e := central_moment_copy k hk α x P (r+1) N
  change |R-1/2-∫ ab, C 0 ab ∂μ| ≤ _ at e
  have a := copies.2
  change |∫ ab, A ab ∂μ| ≤ _ at a
  rw [(field_cosh_mean ρ w hw).2,show P/2=Real.pi*D by dsimp [P]; ring] at a
  dsimp only
  change |R-gridMoment ρ w r N D|≤_
  rw [g,show R-(1/2+((∫ ab, C 0 ab ∂μ)+∫ ab, A ab ∂μ))=
    (R-1/2-∫ ab, C 0 ab ∂μ)-(∫ ab, A ab ∂μ) by ring]
  exact (abs_sub _ _).trans ((add_le_add e a).trans_eq (by push_cast; rfl))

end SurveyPropagation.Fourier
