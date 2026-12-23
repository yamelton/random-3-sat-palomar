module
public import MeasurePort
public import Joint.Literal
import all Joint.Literal
public import Unified.ConcreteSiteBackground
import all Unified.ConcreteSiteBackground
@[expose] public section


/-! The two descriptions of a site use different coordinates. The
independent model records A and B. The intensity model records
1−A and 1−B. We identify the distributions as probability measures. -/
open Filter MeasureTheory Set
open scoped unitInterval Topology
noncomputable section

namespace Random3SAT.Joint
open Unified.Quotient Unified.ConcreteSite
open Stationarity Stationarity.Signs
open ThreeSat.Upper (gapMoment)

def generated (r : ℝ) (y : Literal) := omega (by decide : 0 < 2) r y

theorem warnings_eq (y : Literal) :
    raw 2 y = (Direct.warnings (law y)).map embed := by
  have hp : Measurable pair := by unfold pair; fun_prop
  rw [raw_eq,Direct.warnings,Measure.map_map embed_meas hp]
  congr 1
  funext x
  apply Subtype.ext
  simp only [Function.comp_apply,product,Fin.prod_univ_two,embed,pair]

theorem exponent_eq_gap {r : ℝ} (hr : 0 ≤ r) (y : Literal) (n : ℕ) :
    exponent (generated r y) n =
      (Direct.rate r : ℝ) * (gapMoment (Direct.moment (law y)) n - 1) := by
  unfold exponent generated omega
  dsimp only
  rw [integral_smul_measure, ENNReal.toReal_ofReal (by positivity),smul_eq_mul,
    setIntegral_eq_integral_of_forall_compl_eq_zero]
  · have hm : Measurable (fun p : I => (1 - (p:ℝ))^n - 1) := by fun_prop
    rw [warnings_eq,integral_map embed_meas.aemeasurable hm.aestronglyMeasurable]
    have h := Direct.absence_mean (law y) n
    change _ * (∫ p : Message, ((1 - (p:ℝ))^n - 1) ∂Direct.warnings (law y)) = _
    rw [integral_sub h.integrable (integrable_const _),h.eq,Direct.rate_eq hr]
    norm_num
  · intro x hx
    have e : (x : ℝ) = 0 := le_antisymm (not_lt.mp hx) x.2.1
    simp [e]

def castFactor (u : Factor) : I := ⟨u,u.2.1.le,u.2.2⟩
@[fun_prop] theorem factor_meas : Measurable castFactor := measurable_subtype_coe.subtype_mk

def failurePair (p : Factor × Factor) : Square :=
  flipPair (castFactor p.1,castFactor p.2)

@[fun_prop] theorem failure_meas : Measurable failurePair :=
  flipPair_meas.comp ((factor_meas.comp measurable_fst).prodMk (factor_meas.comp measurable_snd))

theorem background_eq {r : ℝ} (hr : 0 ≤ r) (y : Literal) :
    (background (generated r y)).μ = (sides r (law y)).map failurePair := by
  let m := Direct.signs (law y) (Direct.rate r)
  haveI : IsProbabilityMeasure (m.map castFactor) :=
    Measure.isProbabilityMeasure_map factor_meas.aemeasurable
  have e (n : ℕ) : (∫ x, (x:ℝ)^n ∂m.map castFactor) = Real.exp (exponent (generated r y) n) := by
    erw [integral_map factor_meas.aemeasurable
      (continuous_subtype_val.pow n).aestronglyMeasurable,exponent_eq_gap hr]
    exact (Direct.power_mean (law y) (Direct.rate r) n).eq
  change ((process (generated r y)).law : Measure Square).map flipPair = _
  rw [independent_of_moments _ _ e,Measure.map_prod_map m m factor_meas factor_meas,
    Measure.map_map flipPair_meas (by fun_prop)]
  rfl

theorem normalizer_eq (p : Factor × Factor) : Z (failurePair p) = z p := by
  change 1 - (1 - (p.1:ℝ)) * (1 - (p.2:ℝ)) = _
  unfold z
  ring

theorem message_eq (p : Factor × Factor) : Stationarity.Signs.u (failurePair p) = embed (output p) := by
  apply Subtype.ext
  change N (failurePair p) / Z (failurePair p) = _
  rw [normalizer_eq]
  change ((1-(1-(p.1:ℝ))) * (1-(p.2:ℝ))) / z p = _
  rw [sub_sub_cancel]
  rfl

theorem site_eq {r : ℝ} (hr : 0 ≤ r) (y : Literal) :
    (background (generated r y)).mean = siteCost r (law y) := by
  erw [Background.mean,background_eq hr,integral_map failure_meas.aemeasurable
    Z_m.log.neg.aestronglyMeasurable,siteCost,← integral_neg]
  simp only [Pi.neg_apply,normalizer_eq,siteLog]

theorem update_eq {r : ℝ} (hr : 0 ≤ r) (y : Literal) :
    (background (generated r y)).output.val = ((sides r (law y)).map output).map embed := by
  have hm : Measurable output := ThreeSat.Stability.message_measurable
  change (background (generated r y)).μ.map Stationarity.Signs.u = _
  rw [background_eq hr,Measure.map_map u_m failure_meas,Measure.map_map embed_meas hm]
  exact congrArg (Measure.map · (sides r (law y))) (funext message_eq)

end Random3SAT.Joint

