module
public import SPAnalysis.ZeroCoefficient
import all SPAnalysis.ZeroCoefficient
@[expose] public section


noncomputable section
open MeasureTheory Set Filter
open scoped BigOperators Topology NNReal ENNReal RealInnerProductSpace

namespace SurveyPropagation.Fourier

def signedCoefficient (r : ℕ) (ω : Frequencies) : ℝ :=
  density ω.1 ω.2*(coefficient (node ω.1 ω.2) (r+1)).re

theorem continuous_node (n : ℕ) : Continuous (node n) := by
  have eqn (t : ℝ) : node n t=((n:ℂ)/2)+(t:ℂ)*Complex.I := by
    apply Complex.ext <;> simp [node,Complex.div_ofNat_re,Complex.div_ofNat_im]
  rw [funext eqn]; fun_prop

theorem coef_cont (h n : ℕ) : Continuous (fun t : ℝ => coefficient (node n t) h) := by
  induction h with
  | zero => exact continuous_const
  | succ j ih =>
    simp only [coefficient]
    exact ((continuous_const.sub (continuous_node n)).mul ih).div_const _

theorem signed_meas (r : ℕ) : Measurable (signedCoefficient r) :=
  measurable_from_prod_countable_right fun n => (density_meas n).mul (Complex.continuous_re.comp (coef_cont (r+1) n)).measurable

def zeroLift (f : ℝ → ℝ) (ω : Frequencies) := if ω.1=0 then f ω.2 else 0

theorem integral_zeroLift {f : ℝ → ℝ} (fm : Measurable f) (fi : Integrable f) :
    (∫ ω, zeroLift f ω ∂frequencyMeasure)=∫ t : ℝ, f t := by
  have ii : Integrable (zeroLift f) frequencyMeasure := lift_zero fm fi
  rw [frequencyMeasure,integral_prod _ ii]
  have val (n : ℕ) : (∫ t : ℝ, zeroLift f (n,t))=if n=0 then ∫ t, f t else 0 := by
    by_cases hn : n=0 <;> simp [zeroLift,hn]
  have i := ii.integral_prod_left
  change Integrable (fun n : ℕ => ∫ t : ℝ, zeroLift f (n,t)) (Measure.count : Measure ℕ) at i
  rw [integral_countable' i]
  simp [measureReal_def,val]

def nonzeroPart (r : ℕ) (ω : Frequencies) := if ω.1=0 then 0 else signedCoefficient r ω

theorem nonzero_coeff_int (r : ℕ) : Integrable (nonzeroPart r) frequencyMeasure := by
  have pm : Measurable positiveDensity := by
    apply measurable_from_prod_countable_right; intro n; cases n <;> simp [positiveDensity,density_meas]
  have pos (ω : Frequencies) : 0 ≤ positiveDensity ω := by
    unfold positiveDensity; split <;> first | exact le_rfl | exact density_nonneg ..
  let f (ω : Frequencies) := Real.sqrt (positiveDensity ω)
  have lp : MemLp f 2 frequencyMeasure := by
    apply (memLp_two_iff_integrable_sq pm.sqrt.aestronglyMeasurable).mpr
    simpa only [f,Real.sq_sqrt (pos _)] using density_positive_modes
  let g : ModeSpace := lp.toLp f
  have g_rep : (fun ω => g ω) =ᵐ[frequencyMeasure] f := lp.coeFn_toLp
  apply (L2.integrable_inner (𝕜 := ℝ) (coordVector r) g).congr
  filter_upwards [coordVector_rep r,g_rep] with ω hr hg
  rw [hr,hg]; simp only [RCLike.inner_apply,conj_trivial]
  dsimp only [f]; unfold nonzeroPart positiveDensity signedCoefficient
  by_cases hn : ω.1=0
  · simp [hn]
  · rw [if_neg hn,if_neg hn]
    linear_combination (coefficient (node ω.1 ω.2) (r+1)).re*(Real.sq_sqrt (density_nonneg ω.1 ω.2))

theorem signed_coefficient_int (r : ℕ) : Integrable (signedCoefficient r) frequencyMeasure := by
  have m : Measurable (fun t : ℝ => signedCoefficient r (0,t)) := (signed_meas r).comp (measurable_const.prodMk measurable_id)
  have i := (lift_zero m (zero_coefficient_integrable r)).add (nonzero_coeff_int r)
  apply i.congr
  exact ae_of_all _ fun ω => by rcases ω with ⟨n,t⟩; cases n <;> simp [nonzeroPart]

theorem mark_meas (p : Message) : Measurable (fun ω : Frequencies => (mark (node ω.1 ω.2) p).re) := by
  apply measurable_from_prod_countable_right; intro n
  exact (Complex.continuous_re.comp (Complex.continuous_exp.comp ((continuous_node n).mul continuous_const))).measurable

theorem mark_abs_le (ω : Frequencies) (p : Message) : |(mark (node ω.1 ω.2) p).re| ≤ 1 :=
  (Complex.abs_re_le_norm _).trans (norm_mode_le_one (z := node ω.1 ω.2) (by dsimp [node]; positivity)
    (⟨1-(p:ℝ),sub_pos.mpr p.2.2,sub_le_self _ p.2.1⟩ : Factor))

theorem integral_coefficient_feature (r : ℕ) (p : Message) :
    (∫ ω, signedCoefficient r ω*feature ω.1 ω.2 p ∂frequencyMeasure)=2*(p:ℝ)^(r+1)/((r:ℝ)+1) := by
  rw [←coord_seed_inner,MeasureTheory.L2.inner_def]
  apply integral_congr_ae
  filter_upwards [coordVector_rep r,seed_rep p] with ω hc hs
  rw [hc,hs]
  simp only [RCLike.inner_apply,conj_trivial,basicFeature,signedCoefficient]
  linear_combination -((coefficient (node ω.1 ω.2) (r+1)).re*feature ω.1 ω.2 p)*(Real.sq_sqrt (density_nonneg ω.1 ω.2))

end SurveyPropagation.Fourier
