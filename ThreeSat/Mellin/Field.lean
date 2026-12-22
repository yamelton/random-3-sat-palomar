module
public import OAI.Probability.DilutedSpin.PoissonCompat
public import ThreeSat.Mellin.Powers
import all ThreeSat.Mellin.Powers
@[expose] public section


/-! Transforming a field amounts to exponentiating a single transformed
warning. This identity holds for all the allowed complex parameters. -/
open MeasureTheory Set Real Finset Filter ThreeSat.Stability ThreeSat.Info
open scoped ComplexConjugate NNReal Classical Topology
noncomputable section

namespace ThreeSat.Mellin

open ThreeSat.Tree ThreeSat.Thin ThreeSat.Extremum ThreeSat.Blind


open ProbabilityTheory

def out (E : Experiment) (s : Front) (t : Rear) :=
  ∫ p, character s t p ∂E.law
def osc (E : Experiment) (s : Front) (t : Rear) :=
  out E s t - out E unit t

theorem char_meas (s : Front) (t : Rear) : Measurable (character s t) := by
  unfold character wave; fun_prop

theorem char_int (E : Experiment) (s : Front) (t : Rear) :
    Integrable (character s t) E.law :=
  E.finite.mono' (char_meas s t).aestronglyMeasurable (ae_of_all _ (char_le _ _))

theorem signal_int (E : Experiment) (s : Front) (t : Rear) :
    Integrable (signal s t) E.law := by
  simp_rw [funext (signal_def s t)]
  exact (char_int E s t).sub (char_int E unit t)

theorem osc_eq (E : Experiment) (s : Front) (t : Rear) :
    osc E s t = ∫ p, signal s t p ∂E.law := by
  simp_rw [signal_def]
  rw [integral_sub (char_int E _ _) (char_int E _ _)]; rfl

theorem out_bound (E : Experiment) (s : Front) (t : Rear) :
    ‖out E s t‖ ≤ ∫ p, xGap p ∂E.law :=
  (norm_integral_le_integral_norm _).trans
    (integral_mono (char_int E s t).norm E.finite (char_le s t))

theorem osc_bound (E : Experiment) (s : Front) (t : Rear) :
    ‖osc E s t‖ ≤ 2*(∫ p, xGap p ∂E.law) :=
  (norm_sub_le _ _).trans ((add_le_add (out_bound E s t) (out_bound E _ t)).trans_eq
    (two_mul _).symm)

@[fun_prop] theorem out_m (E : Experiment) :
    Measurable (fun z : Node => out E z.1 z.2) :=
  (character_m.stronglyMeasurable.integral_prod_right' (ν := E.law)).measurable

@[fun_prop] theorem osc_m (E : Experiment) :
    Measurable (fun z : Node => osc E z.1 z.2) :=
  by
    simp_rw [osc_eq]
    exact (signal_m.stronglyMeasurable.integral_prod_right' (ν := E.law)).measurable

theorem out_merge (E D : Experiment) (s : Front) (t : Rear) :
    out (merge E D) s t = out E s t * out D s t := by
  change (∫ p, character s t p ∂(E.law.prod D.law).map Blind.join) = _
  rw [integral_map join_m.aemeasurable
    (char_meas s t).aestronglyMeasurable]
  simp_rw [character_join]
  rw [integral_prod_mul]; rfl

theorem osc_merge (E D : Experiment) (s : Front) (t : Rear) :
    osc E s t * osc D s t =
      osc (merge E D) s t - osc E s t * out D unit t - osc D s t * out E unit t := by
  simp only [osc,out_merge]
  ring

theorem field_sum (E : Experiment) (s : Front) (t : Rear) (r : ℝ≥0) :
    HasSum (fun n => (poissonPMFReal r n:ℂ) * (out E s t)^n) (out (E.sign r) s t) := by
  unfold out Experiment.sign
  simp only [mix_sum]
  have hi := char_int (E.sign r) s t
  change Integrable (character s t) (mix r E.law atLeastOne) at hi
  rw [mix_sum] at hi
  apply (hasSum_integral_measure hi).congr_fun
  intro n
  have hm : Measurable (character s t) :=
    char_meas s t
  rw [integral_smul_measure,integral_map (atLeastOne_meas n).aemeasurable hm.aestronglyMeasurable,
    poissonMeasure_singleton,ENNReal.toReal_ofReal (by positivity),Complex.real_smul]
  simp_rw [char_batch]
  rw [copies,integral_fintype_prod_eq_prod (fun _ : Fin n => character s t)]
  simp [poissonPMFReal]

theorem out_sign (E : Experiment) (s : Front) (t : Rear) (r : ℝ≥0) :
    out (E.sign r) s t = Complex.exp (r*(out E s t-1)) := by
  apply (field_sum E s t r).unique
  rw [show (r:ℂ)*(out E s t-1) = -(r:ℂ)+r*out E s t by ring,Complex.exp_add,
    Complex.exp_eq_exp_ℂ]
  apply ((NormedSpace.expSeries_div_hasSum_exp ℂ ((r:ℂ)*out E s t)).mul_left
    (NormedSpace.exp ℂ (-(r:ℂ)))).congr_fun
  intro n
  rw [poissonPMFReal,← Complex.exp_eq_exp_ℂ]
  push_cast
  rw [mul_pow]
  ring

end ThreeSat.Mellin
