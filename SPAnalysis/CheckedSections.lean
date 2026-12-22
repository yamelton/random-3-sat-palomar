module
public import SPAnalysis.PhysicalForm
import all SPAnalysis.PhysicalForm
public import SPAnalysis.ActiveWeights
import all SPAnalysis.ActiveWeights
@[expose] public section


noncomputable section
open MeasureTheory Set SurveyPropagation SurveyPropagation.Fourier
open scoped NNReal
namespace SPA.Global
set_option maxRecDepth 8000

private def resolvedLinear (ρ : ℝ≥0) (w : SurveyPropagation.Law) {σ τ : ℝ} (t0 : 0≤τ) (st : τ<σ) :
    ModeSpace →ₗ[ℝ] ModeSpace where
  toFun := resolved ρ w t0 st
  map_add' f g := by
    apply Lp.ext
    filter_upwards [resolved_rep ρ w t0 st (f+g),Lp.coeFn_add f g,Lp.coeFn_add (resolved ρ w t0 st f) (resolved ρ w t0 st g),
      resolved_rep ρ w t0 st f,resolved_rep ρ w t0 st g] with ω h hs ht hf hg
    simp only [Pi.add_apply] at *
    rw [h,ht,hs,hf,hg,mul_add]
  map_smul' c f := by
    apply Lp.ext
    filter_upwards [resolved_rep ρ w t0 st (c • f),Lp.coeFn_smul c f,Lp.coeFn_smul c (resolved ρ w t0 st f),
      resolved_rep ρ w t0 st f] with ω h hs ht hf
    simp only [RingHom.id_apply,Pi.smul_apply,smul_eq_mul] at *
    rw [h,ht,hs,hf]; ring

/-- A successful small-k Gram trace supplies the required operator bound
on every finite coordinate set of the actual interpolated warning law. -/
theorem checked_sections {k T d : ℕ} {b : MomentBounds} {tables : Array ModeTables}
    {sigma tau dr wr : I} {result : GramResult} (tr : GramTrace k b tables sigma tau dr wr result)
    (built : fourierTables T d=some tables) (dim : result.dim≤d) (hk : 0<k-1) (x y : SurveyPropagation.Law)
    (hx : MomentInput k b x) (hy : MomentInput k b y) (s : Icc (0:ℝ) 1)
    (ρ : ℝ≥0) {σ τ A C : ℝ} (t0 : 0≤τ) (st : τ<σ) (hs : sigma.Contains σ) (ht : tau.Contains τ)
    (hr : (scale dr k).Contains (2*(ρ:ℝ))) (hA : (momentScale k wr).Contains A) (ap : 0≤A)
    (hc : b.cap.Contains C) (c1 : 1≤C) (indices : Finset ℕ) (g : ModeSpace) :
    let w := mixedWarnings (productLaw (k-1) hk x) (productLaw (k-1) hk y) s
    (∑ i ∈ indices,(A*(inputUpper b C i)^(k-2))*(inner ℝ (attenuationMap ρ w (unitCoord i)) g)^2)≤σ*‖g‖^2 := by
  let w := mixedWarnings (productLaw (k-1) hk x) (productLaw (k-1) hk y) s
  let a := fun i => A*(inputUpper b C i)^(k-2)
  let ds := tr.active
  let D := excessAt ds
  have major := fun i => checked_weight_bound tr.block hA ap ht hc c1 i (fun j hj => I.valid_of_contains (hx.head j hj).2.1)
  apply resolvent_sections ρ w ds.size a D (excess_nonnegative tr.block) t0 st major _ indices g
  intro c
  let L := resolvedLinear ρ w t0 st
  let v (i : Fin ds.size) := (c i.val*Real.sqrt (D i.val))*Real.sqrt (((i.val:ℝ)+1)/2)
  have sumEq : (∑ i ∈ Finset.range ds.size,c i • (Real.sqrt (D i) • resolved ρ w t0 st (unitCoord i))) =
      L (coordSum v) := by
    rw [←Fin.sum_univ_eq_sum_range,coordSum,map_sum]; apply Finset.sum_congr rfl; intro i _
    change c i.val • (Real.sqrt (D i.val) • L (unitCoord i.val))=L (v i • coordVector i.val)
    simp only [unitCoord,map_smul,smul_smul,v,mul_assoc]
  have scaleEq : diagonalCost v σ τ (fun i => ds[i]!.upper) = (σ-τ)*(∑ i ∈ Finset.range ds.size,(c i)^2)/2 := by
    rw [diagonalCost,←Fin.sum_univ_eq_sum_range,Finset.mul_sum,Finset.sum_div]
    apply Finset.sum_congr rfl; intro i _
    have pos := excess_positive tr.block i.isLt
    have eqd : D i.val=ds[i.val]!.upper := if_pos i.isLt
    change 0<D i.val at pos
    dsimp only [v]; simp only [mul_pow,Real.sq_sqrt pos.le,Real.sq_sqrt (by positivity : 0≤((i.val:ℝ)+1)/2)]
    rw [←eqd,Nat.cast_add_one]
    field_simp [pos.ne'] <;> ring
  have diag : gramComparison v tr.zeroBounds tr.modes ≤ diagonalCost v σ τ (fun i => ds[i]!.upper) := by
    by_cases nz : v=0
    · rw [nz]
      simp [gramComparison,diagonalCost,diagonalGram,fullGram,harmonicMass,summedCorrection]
    · have p := physical_matrix_positive built tr dim hs ht v nz
      have h := physical_form_identity v tr.zeroBounds tr.modes σ τ (fun i => ds[i]!.upper)
      have p' := lt_of_lt_of_eq p h
      exact (sub_pos.mp p').le
  have h := (comparison_upper tr built hk x y hx hy s ρ t0 st hs ht hr v).trans diag
  rw [scaleEq] at h
  rw [sumEq]
  change ‖resolved ρ w t0 st (coordSum v)‖^2≤_
  exact (div_le_div_iff_of_pos_right (by norm_num : (0:ℝ)<2)).mp h

end SPA.Global
