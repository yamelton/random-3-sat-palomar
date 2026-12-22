module
public import Stationarity.OneClause
import all Stationarity.OneClause
@[expose] public section


/-! Exact mean cost of an independent signed insertion in the physical
Poisson background. This calculation precedes differentiation of the
Poisson series. The density is derived when the two laws are subtracted. -/

open MeasureTheory Set Filter
noncomputable section
namespace Stationarity
namespace AddClause
open Signs

def warning (d : ℕ) (Q : Law) := starClause (d-1) Q Q

theorem regroup (hd : 1 ≤ d) (A Q : Law) :
    (starClause d A Q : Measure Square) = (mulLaw A (warning d Q) : Measure Square) := by
  apply eq_of_all_mixedMoment
  intro n l
  rcases d with _|k
  · omega
  rw [starClause_moment,mulLaw_moment,warning,starClause_moment]
  simp only [Nat.succ_sub_one, pow_succ']

def localMean (d : ℕ) (Q : Law) (x : Square) :=
  ∫ p, localCost x.1 x.2 p ∂(warning d Q : Measure Square)

theorem mean_clause {ρ : ProbabilityMeasure UnitI} {A Q : Law} {d : ℕ}
    (hd : 1 ≤ d) (hA : A ∈ admissible ρ) (hQ : Q ∈ admissible ρ) (hp : PriorSurvival A) :
    Integrable (localMean d Q) (A : Measure Square) ∧
    clauseCost d A Q = ∫ x, localMean d Q x ∂(A : Measure Square) := by
  let f (p : Square) := bracket (1-(p.1:ℝ)) (1-(p.2:ℝ))
  have hm : Measurable f := by unfold f bracket; fun_prop
  have hs := hp.starClause Q d
  have h : Integrable f (starClause d A Q : Measure Square) :=
    clause_bracket_integrable (starClause_calibrated hA.2 hQ.2 d) hs.1 hs.2
  rw [regroup hd, mulLaw_measure, integrable_map_measure hm.aestronglyMeasurable
    measurable_pairProduct.aemeasurable] at h
  refine ⟨h.integral_prod_left, ?_⟩
  change (∫ p, f p ∂(starClause d A Q : Measure Square)) = _
  rw [regroup hd, mulLaw_measure, integral_map measurable_pairProduct.aemeasurable
    hm.aestronglyMeasurable]
  exact integral_prod _ h

/-- At the first sign, a fresh clause with request probability p
changes the no-request probability A to A(1-p). -/
theorem insert_normalizer (s : Square) (p : ℝ) :
    ((1-(s.1:ℝ))*(1-p)) + (1-(s.2:ℝ)) -
      ((1-(s.1:ℝ))*(1-p))*(1-(s.2:ℝ)) =
      Z s * (1-(u s:ℝ)*p) := by
  rw [mul_sub (Z s), ← mul_assoc (Z s), Zu]
  unfold N Z
  ring

def raw (d : ℕ) (Q : Law) (z : Pair) :=
  ∫ p, updated (Z (pri z)) (Z (post z)) (out z).1 (out z).2 p
    ∂(warning d Q : Measure Square)

def signedCost (d : ℕ) (r : ℝ) (A Q R : Law) :=
  ∫ z, raw d R z - raw d Q z ∂both (poissonRow d r A)

variable {ρ : ProbabilityMeasure UnitI} {A Q R : Law} {d : ℕ} {r : ℝ}

theorem signedCost_eq (hd : 1 ≤ d) (F : PriorFixed ρ d r)
    (hA : A ∈ admissible ρ) (hQ : Q ∈ admissible ρ) (hR : R ∈ admissible ρ) :
    signedCost d r A Q R =
      clauseCost d (treeUpdate d r A) R - clauseCost d (treeUpdate d r A) Q := by
  have ha := priorSurvival_of_admissible hA F.below F.integrable
  have ht := F.preserves hA
  have hp := priorSurvival_of_admissible ht F.below F.integrable
  obtain ⟨iQ,eQ⟩ := mean_clause hd ht hQ hp
  obtain ⟨iR,eR⟩ := mean_clause hd ht hR hp
  let g (x : Square) := localMean d R x - localMean d Q x
  have ig : Integrable g (treeUpdate d r A : Measure Square) := iR.sub iQ
  rw [eR,eQ,← integral_sub iR iQ]
  change _ = ∫ x, g x ∂(treeUpdate d r A : Measure Square)
  rw [tree_law hA.2 ha, physical] at ig ⊢
  rw [integral_map out_m.aemeasurable ig.aestronglyMeasurable,
    integral_withDensity_eq_integral_toReal_smul t_m
      (Eventually.of_forall fun _ => ENNReal.ofReal_lt_top)]
  have hs := poisson_safe ha d r
  have hu : ∀ᵐ z ∂both (poissonRow d r A), ((out z).1:ℝ) < 1 := by
    unfold both
    filter_upwards [Measure.quasiMeasurePreserving_snd.ae hs] with z hz
    have ne : N (pri z) < Z (pri z) := by
      change (1-(z.1.1:ℝ)) * z.2.1 < 1 - (z.1.1:ℝ) * z.2.1
      change (z.2.1:ℝ) < 1 at hz
      linarith
    exact (div_lt_one (lt_of_le_of_lt (N_pos _) ne)).mpr ne
  have eq := hQ.1.trans hR.1.symm
  unfold signedCost
  refine integral_congr_ae ?_
  filter_upwards [denom hs,hu] with z hz hu'
  rw [smul_eq_mul,t,ENNReal.toReal_ofReal (div_nonneg (Z_pos _) hz.le)]
  exact signed_insertion (Z (post z)) (out z).2 hz ⟨(out z).1.property.1,hu'⟩
    (starClause_calibrated hQ.2 hQ.2 (d-1)) (starClause_calibrated hR.2 hR.2 (d-1))
    (starClause_prior_eq eq eq (d-1))

end AddClause
end Stationarity
