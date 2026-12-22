module
public import Unified.MellinWeight
import all Unified.MellinWeight
@[expose] public section


/-! The operator of one sign-randomized whole-clause insertion, including
its commutation and integrability on the weighted function space. -/
noncomputable section
namespace Stationarity.PoissonMix
open MeasureTheory Set Filter Signs AddClause
open scoped NNReal
variable {Q R : Law} {d : ℕ} {f g : Pair → ℝ} {μ ν : Measure Pair}

def shift (μ : Measure Pair) (f : Pair → ℝ) (z : Pair) :=
  ∫ w, f (merge z w) ∂μ

theorem Controlled.translate (h : Controlled f) (z : Pair) :
    Controlled (fun w => f (merge z w)) := by
  obtain ⟨K,hK,k⟩ := h.bound
  refine ⟨h.meas.comp (merge_z z),K * gauge z,mul_nonneg hK (gauge_pos _).le,fun w => ?_⟩
  rw [mul_assoc]
  exact (k _).trans (mul_le_mul_of_nonneg_left (gauge_merge z w) hK)

theorem Controlled.two (h : Controlled f)
    (hu : Integrable gauge μ) (hv : Integrable gauge ν) :
    Integrable (fun x : Pair × Pair => f (merge x.1 x.2)) (μ.prod ν) := by
  obtain ⟨K,hK,k⟩ := h.bound
  refine ((hu.mul_prod hv).const_mul K).mono' (h.meas.comp merge_m).aestronglyMeasurable ?_
  refine Eventually.of_forall fun x => ?_
  rw [Real.norm_eq_abs]
  exact (k _).trans (mul_le_mul_of_nonneg_left (gauge_merge _ _) hK)

theorem Controlled.step [SFinite μ] (h : Controlled f) (hu : Integrable gauge μ) :
    Controlled (shift μ f) := by
  obtain ⟨K,hK,k⟩ := h.bound
  refine ⟨(h.meas.comp merge_m).stronglyMeasurable.integral_prod_right'.measurable,
    K * (∫ x, gauge x ∂μ),mul_nonneg hK (integral_nonneg fun _ => (gauge_pos _).le),
    fun z => ?_⟩
  unfold shift
  rw [← Real.norm_eq_abs, mul_right_comm, ← integral_const_mul]
  refine norm_integral_le_of_norm_le (hu.const_mul _) (Eventually.of_forall fun w => ?_)
  rw [Real.norm_eq_abs,mul_assoc]
  exact (k _).trans (mul_le_mul_of_nonneg_left (gauge_merge _ _) hK)

theorem shift_sub (hf : Controlled f) (hg : Controlled g) (hu : Integrable gauge μ) :
    shift μ (fun z => f z - g z) = fun z => shift μ f z - shift μ g z := by
  funext z
  exact integral_sub ((hf.translate z).integrable hu) ((hg.translate z).integrable hu)

theorem commute [SFinite μ] [SFinite ν] (hf : Controlled f)
    (hu : Integrable gauge μ) (hv : Integrable gauge ν) :
    shift μ (shift ν f) = shift ν (shift μ f) := by
  funext z
  have H := (hf.translate z).two hu hv
  have e : Integrable (Function.uncurry (fun u v => f (merge (merge z u) v))) (μ.prod ν) := by
    simpa only [Function.uncurry_def,merge_assoc] using H
  unfold shift
  rw [integral_integral_swap e]
  apply integral_congr_ae
  refine Eventually.of_forall fun v => integral_congr_ae (Eventually.of_forall fun u => ?_)
  dsimp only
  rw [merge_assoc,merge_assoc,merge_comm u v]

def kick (d : ℕ) (Q : Law) : Measure Pair :=
  (1/2:ℝ≥0) • (((warning d Q : Measure Square).map (fun p => (p,(0:Square)))) +
    ((warning d Q : Measure Square).map (fun p => ((0:Square),p))))

instance (d : ℕ) (Q : Law) : IsFiniteMeasure (kick d Q) := by unfold kick; infer_instance

theorem kick_gauge (d : ℕ) (hp : PriorSurvival Q) :
    Integrable gauge (kick d Q) := by
  have h : Integrable W (warning d Q : Measure Square) :=
    (integrable_const 1).add (hp.starClause Q (d-1)).2
  unfold kick
  apply Integrable.smul_measure_nnreal
  apply Integrable.add_measure
  · rw [integrable_map_measure gauge_m.aestronglyMeasurable
      (show Measurable (fun p : Square => (p,(0:Square))) by fun_prop).aemeasurable]
    exact h.mul_const (W 0)
  rw [integrable_map_measure gauge_m.aestronglyMeasurable
    (show Measurable (fun p : Square => ((0:Square),p)) by fun_prop).aemeasurable]
  exact h.const_mul (W 0)

def addLeft (d : ℕ) (Q : Law) (f : Pair → ℝ) (z : Pair) :=
  ∫ p, f (insert (z,p)) ∂(warning d Q : Measure Square)

theorem kick_eq (d : ℕ) (hp : PriorSurvival Q) (hf : Controlled f) (z : Pair) :
    shift (kick d Q) f z = 1/2 * (addLeft d Q f z +
      ∫ p, f (merge z (0,p)) ∂(warning d Q : Measure Square)) := by
  let l (p : Square) : Pair := (p,0)
  let r (p : Square) : Pair := (0,p)
  have hl : Measurable l := by unfold l; fun_prop
  have hr : Measurable r := by unfold r; fun_prop
  have hi : Integrable W (warning d Q : Measure Square) :=
    (integrable_const 1).add (hp.starClause Q (d-1)).2
  have il : Integrable gauge ((warning d Q : Measure Square).map l) := by
    rw [integrable_map_measure gauge_m.aestronglyMeasurable hl.aemeasurable]
    exact hi.mul_const (W 0)
  have ir : Integrable gauge ((warning d Q : Measure Square).map r) := by
    rw [integrable_map_measure gauge_m.aestronglyMeasurable hr.aemeasurable]
    exact hi.const_mul (W 0)
  have hm := (hf.translate z).meas
  rw [shift,kick,integral_smul_nnreal_measure, NNReal.smul_def, smul_eq_mul,
    integral_add_measure ((hf.translate z).integrable il) ((hf.translate z).integrable ir),
    integral_map hl.aemeasurable hm.aestronglyMeasurable,integral_map hr.aemeasurable hm.aestronglyMeasurable]
  simp [l,r,addLeft,insert,merge,glue_zero]

def Sym (f : Pair → ℝ) := ∀ z, f z.swap = f z

theorem sym_kick (d : ℕ) (hp : PriorSurvival Q) (hf : Controlled f)
    (hs : Sym f) (z : Pair) :
    shift (kick d Q) f z = 1/2 * (addLeft d Q f z + addLeft d Q f z.swap) := by
  rw [kick_eq d hp hf]
  have e (p : Square) : f (merge z (0,p)) = f (insert (z.swap,p)) := by
    rw [← hs (merge _ _)]
    simp [merge,glue_zero,insert]
  simp only [e,addLeft]

theorem sym_step (d : ℕ) (hp : PriorSurvival Q) (hf : Controlled f)
    (hs : Sym f) : Sym (shift (kick d Q) f) := by
  intro z
  rw [sym_kick d hp hf hs,sym_kick d hp hf hs, Prod.swap_swap,add_comm]

end Stationarity.PoissonMix
