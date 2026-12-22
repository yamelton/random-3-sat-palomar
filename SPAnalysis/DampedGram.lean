module
public import SPAnalysis.FeatureSpace
import all SPAnalysis.FeatureSpace
@[expose] public section


noncomputable section
open MeasureTheory Set Filter
open scoped BigOperators Topology NNReal ENNReal RealInnerProductSpace

namespace SurveyPropagation.Fourier

def attenuation (ρ : ℝ≥0) (w : Law) (ω : Frequencies) : ℝ := Real.sqrt (damping ρ w ω.1 ω.2)

private theorem att_bound (ρ : ℝ≥0) (w : Law) (ω : Frequencies) : ‖attenuation ρ w ω‖ ≤ 1 := by
  rw [attenuation,Real.norm_of_nonneg (Real.sqrt_nonneg _)]
  exact (Real.sqrt_le_one).mpr (damping_le_one ..)

private theorem att_mem (ρ : ℝ≥0) (w : Law) (f : ModeSpace) :
    MemLp (fun ω => attenuation ρ w ω*f ω) 2 frequencyMeasure := by
  have hm : Measurable (attenuation ρ w) := measurable_from_prod_countable_right fun n => (damping_measurable ρ w n).sqrt
  apply (Lp.memLp f).of_le (hm.aestronglyMeasurable.mul (Lp.aestronglyMeasurable f))
  exact ae_of_all _ fun ω => (norm_mul _ _).le.trans (mul_le_of_le_one_left (norm_nonneg _) (att_bound ..))

private def att (ρ : ℝ≥0) (w : Law) (f : ModeSpace) : ModeSpace := (att_mem ρ w f).toLp _

private theorem att_rep (ρ : ℝ≥0) (w : Law) (f : ModeSpace) :
    (fun ω => att ρ w f ω) =ᵐ[frequencyMeasure] (fun ω => attenuation ρ w ω*f ω) :=
  (att_mem ρ w f).coeFn_toLp

private theorem att_contract (ρ : ℝ≥0) (w : Law) (f : ModeSpace) : ‖att ρ w f‖ ≤ ‖f‖ := by
  apply Lp.norm_le_norm_of_ae_le
  filter_upwards [att_rep ρ w f] with ω h
  rw [h,norm_mul]
  exact mul_le_of_le_one_left (norm_nonneg _) (att_bound ..)

private def attLinear (ρ : ℝ≥0) (w : Law) : ModeSpace →ₗ[ℝ] ModeSpace where
  toFun := att ρ w
  map_add' f g := by
    apply Lp.ext
    filter_upwards [att_rep ρ w (f+g),Lp.coeFn_add f g,Lp.coeFn_add (att ρ w f) (att ρ w g),
      att_rep ρ w f,att_rep ρ w g] with ω h hs ht hf hg
    simp only [Pi.add_apply] at *
    rw [h,ht,hs,hf,hg,mul_add]
  map_smul' c f := by
    apply Lp.ext
    filter_upwards [att_rep ρ w (c • f),Lp.coeFn_smul c f,Lp.coeFn_smul c (att ρ w f),
      att_rep ρ w f] with ω h hs ht hf
    simp only [RingHom.id_apply,Pi.smul_apply,smul_eq_mul] at *
    rw [h,ht,hs,hf]; ring

def attenuationMap (ρ : ℝ≥0) (w : Law) : ModeSpace →L[ℝ] ModeSpace :=
  (attLinear ρ w).mkContinuous 1 (fun f => by simpa only [one_mul] using att_contract ρ w f)

theorem attenuation_rep (ρ : ℝ≥0) (w : Law) (f : ModeSpace) :
    (fun ω => attenuationMap ρ w f ω) =ᵐ[frequencyMeasure] (fun ω => attenuation ρ w ω*f ω) := att_rep ρ w f

theorem attenuation_contracts (ρ : ℝ≥0) (w : Law) (f : ModeSpace) : ‖attenuationMap ρ w f‖ ≤ ‖f‖ :=
  att_contract ρ w f

theorem damped_seed (ρ : ℝ≥0) (w : Law) (p y : Message) :
    ⟪attenuationMap ρ w (seed p),attenuationMap ρ w (seed y)⟫=kernelValue ρ w p y := by
  let f (ω : Frequencies) := ground p y ω.1 ω.2*damping ρ w ω.1 ω.2
  have eqn (ω : Frequencies) :
      (attenuation ρ w ω*basicFeature p ω)*(attenuation ρ w ω*basicFeature y ω)=f ω := by
    unfold f attenuation basicFeature ground
    have a : (Real.sqrt (damping ρ w ω.1 ω.2))^2=damping ρ w ω.1 ω.2 := Real.sq_sqrt (Real.exp_nonneg _)
    have b := Real.sq_sqrt (density_nonneg ω.1 ω.2)
    calc
      _ = (Real.sqrt (damping ρ w ω.1 ω.2))^2*(Real.sqrt (density ω.1 ω.2))^2*
        (feature ω.1 ω.2 p*feature ω.1 ω.2 y) := by ring
      _ = _ := by rw [a,b]; ring
  have dm : Measurable (fun ω : Frequencies => attenuation ρ w ω) :=
    measurable_from_prod_countable_right fun n => (damping_measurable ρ w n).sqrt
  have fm : Measurable f := by
    have hh := (dm.mul (basic_meas p)).mul (dm.mul (basic_meas y))
    simpa only [funext eqn] using hh
  have pos (ω : Frequencies) : 0 ≤ f ω := mul_nonneg (ground_nonneg ..) (Real.exp_nonneg _)
  have val := (integrate_modes fm pos (damped_ground_integrable ρ w p y) (gram_average ρ w p y)).2
  rw [MeasureTheory.L2.inner_def,←show (∫ ω, f ω ∂frequencyMeasure)=kernelValue ρ w p y from val]
  apply integral_congr_ae
  filter_upwards [attenuation_rep ρ w (seed p),attenuation_rep ρ w (seed y),seed_rep p,seed_rep y] with ω hp hy sp sy
  rw [hp,hy,sp,sy,←eqn]
  simp [RCLike.inner_apply,mul_comm]

end SurveyPropagation.Fourier
