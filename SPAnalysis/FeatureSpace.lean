module
public import SPAnalysis.SignalKernel
import all SPAnalysis.SignalKernel
public import Mathlib.MeasureTheory.Function.L2Space
@[expose] public section


noncomputable section
open MeasureTheory Set Complex
open scoped BigOperators NNReal ENNReal RealInnerProductSpace

namespace SurveyPropagation.Fourier

abbrev Frequencies := ℕ × ℝ
def frequencyMeasure : Measure Frequencies := (Measure.count : Measure ℕ).prod volume

theorem density_meas (n : ℕ) : Measurable (density n) := by
  cases n with
  | zero =>
    have eqn (t : ℝ) : density 0 t = if t=0 then density 0 0 else 2/(|t| * Real.sinh (Real.pi*|t|)) := by
      by_cases h : t=0
      · simp [h]
      rw [if_neg h]
      rcases lt_or_gt_of_ne h with hn|hp
      · rw [abs_of_neg hn,←density_zero (neg_pos.mpr hn),density_even]
      · rw [abs_of_pos hp,density_zero hp]
    rw [funext eqn]
    exact Measurable.ite (measurableSet_singleton 0) measurable_const (by fun_prop)
  | succ n => exact (density_continuous _ (by omega)).measurable

def basicFeature (p : Message) (ω : Frequencies) : ℝ :=
  Real.sqrt (density ω.1 ω.2)*feature ω.1 ω.2 p

theorem basic_meas (p : Message) : Measurable (basicFeature p) := by
  apply measurable_from_prod_countable_right
  intro n; change Measurable (fun t : ℝ => Real.sqrt (density n t)*feature n t p)
  apply (density_meas n).sqrt.mul
  have ne (t : ℝ) : node n t = ((n:ℂ)/2)+(t:ℂ)*Complex.I := by apply Complex.ext <;> simp [node,Complex.div_ofNat_re,Complex.div_ofNat_im]
  unfold feature mark
  simp_rw [ne]
  apply Continuous.measurable
  fun_prop

theorem integrate_modes {f : Frequencies → ℝ} (fm : Measurable f) (f0 : ∀ ω, 0 ≤ f ω)
    (fi : ∀ n, Integrable (fun t : ℝ => f (n,t))) {v : ℝ} (hs : HasSum (fun n => ∫ t : ℝ, f (n,t)) v) :
    Integrable f frequencyMeasure ∧ (∫ ω, f ω ∂frequencyMeasure)=v := by
  let g (n : ℕ) := ∫ t : ℝ, f (n,t)
  have g0 (n : ℕ) : 0 ≤ g n := integral_nonneg fun t => f0 (n,t)
  have gi : Integrable g (Measure.count : Measure ℕ) := by
    rw [integrable_count_iff]
    simpa only [Real.norm_eq_abs,abs_of_nonneg (g0 _),g] using hs.summable
  have abs_eq (n : ℕ) (t : ℝ) : ‖f (n,t)‖=f (n,t) := Real.norm_of_nonneg (f0 _)
  have prod : Integrable f frequencyMeasure := by
    apply (integrable_prod_iff fm.aestronglyMeasurable).2
    exact ⟨ae_of_all _ fi,by simpa only [abs_eq] using gi⟩
  refine ⟨prod,?_⟩
  rw [frequencyMeasure,integral_prod f prod]
  change (∫ n, g n ∂(Measure.count : Measure ℕ))=_
  rw [integral_countable gi]
  simpa [measureReal_def] using hs.tsum_eq

theorem seed_integral (p y : Message) :
    Integrable (fun ω => basicFeature p ω*basicFeature y ω) frequencyMeasure ∧
      (∫ ω, basicFeature p ω*basicFeature y ω ∂frequencyMeasure)=originValue p y := by
  have eqn (ω : Frequencies) : basicFeature p ω*basicFeature y ω=ground p y ω.1 ω.2 := by
    unfold basicFeature ground
    linear_combination (feature ω.1 ω.2 p*feature ω.1 ω.2 y)*(Real.sq_sqrt (density_nonneg ω.1 ω.2))
  apply integrate_modes (f := fun ω => basicFeature p ω * basicFeature y ω) ((basic_meas p).mul (basic_meas y))
  · intro ω; rw [eqn]; exact ground_nonneg .. 
  · intro n; simp_rw [eqn]; exact ground_integrable _ _ _
  · simp_rw [eqn]; exact at_origin_series p y

abbrev ModeSpace := Lp ℝ 2 frequencyMeasure

theorem seed_mem (p : Message) : MemLp (basicFeature p) 2 frequencyMeasure := by
  apply (memLp_two_iff_integrable_sq (basic_meas p).aestronglyMeasurable).2
  simpa only [sq] using (seed_integral p p).1

def seed (p : Message) : ModeSpace := (seed_mem p).toLp (basicFeature p)

theorem seed_rep (p : Message) : (fun ω => seed p ω) =ᵐ[frequencyMeasure] basicFeature p :=
  (seed_mem p).coeFn_toLp

theorem seed_inner (p y : Message) : ⟪seed p,seed y⟫=originValue p y := by
  rw [MeasureTheory.L2.inner_def,←(seed_integral p y).2]
  apply integral_congr_ae
  filter_upwards [seed_rep p,seed_rep y] with ω hp hy
  rw [hp,hy]; simp [RCLike.inner_apply,mul_comm]

def featureVector {N : ℕ} (P : Fin N → Message) (c : Fin N → ℝ) : ModeSpace :=
  ∑ i, c i • seed (P i)

theorem vector_inner {N M : ℕ} (P : Fin N → Message) (c : Fin N → ℝ) (Q : Fin M → Message) (d : Fin M → ℝ) :
    ⟪featureVector P c,featureVector Q d⟫ = ∑ i, ∑ j, (c i*d j)*originValue (P i) (Q j) := by
  simp only [featureVector,sum_inner,inner_sum,real_inner_smul_left,real_inner_smul_right,seed_inner]
  rw [Finset.sum_comm]
  apply Finset.sum_congr rfl; intro i _
  apply Finset.sum_congr rfl; intro j _; ring

theorem vector_norm_sq {N : ℕ} (P : Fin N → Message) (c : Fin N → ℝ) :
    ‖featureVector P c‖^2 = ∑' h : ℕ, 2*(signal P c (h+1))^2/((h:ℝ)+1) := by
  rw [←real_inner_self_eq_norm_sq,vector_inner,(origin_signal P c).tsum_eq]; rfl

theorem vector_difference_series {N M : ℕ} (P : Fin N → Message) (c : Fin N → ℝ)
    (Q : Fin M → Message) (d : Fin M → ℝ) :
    HasSum (fun j : ℕ => 2*(signal P c (j+1)-signal Q d (j+1))^2/((j:ℝ)+1))
      (‖featureVector P c-featureVector Q d‖^2) := by
  rw [norm_sub_sq_real,vector_norm_sq,vector_norm_sq,vector_inner,(origin_signal P c).tsum_eq,
    (origin_signal Q d).tsum_eq]
  apply (((origin_signal P c).sub ((cross_signal P c Q d).mul_left 2)).add (origin_signal Q d)).congr_fun
  intro j
  ring

end SurveyPropagation.Fourier
