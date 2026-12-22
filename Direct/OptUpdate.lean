module
public import MeasurePort
public import Direct.OptComparison
import all Direct.OptComparison
public import Direct.Attainment
import all Direct.Attainment
public import Direct.Identity
import all Direct.Identity
public import ThreeSat.Weak.Cube
import all ThreeSat.Weak.Cube
@[expose] public section


/-! The survey update preserves the finiteness of the clause cost.
A positive mean makes every positive-order moment strictly positive. -/
open MeasureTheory Set Filter Finset
open scoped NNReal Classical Topology
noncomputable section

namespace Random3SAT.Optimal

open ThreeSat.Upper (moments row response signMoment gapMoment)
open Random3SAT.Direct
open ThreeSat (Mean)


def update (c : ℝ) (ν : Survey) : Survey :=
  ⟨(sides c ν).map output,
    Measure.isProbabilityMeasure_map ThreeSat.Stability.message_measurable.aemeasurable⟩

variable {ν ξ : Survey} {c : ℝ}

theorem update_mean (c : ℝ) (ν : Survey) (j : ℕ) :
    Mean (sides c ν) (fun p => (output p:ℝ)^j) (moment (update c ν) j) := by
  have hm : Measurable output := ThreeSat.Stability.message_measurable
  constructor
  · exact ThreeSat.Tree.bounded' (by fun_prop) (b:=1) fun p =>
      ⟨pow_nonneg (output p).2.1 _, pow_le_one₀ (output p).2.1 (output p).2.2.le⟩
  have he := (expectation (update c ν) j).eq
  change (∫ x, (x:ℝ)^j ∂(sides c ν).map output) = _ at he
  rw [integral_map hm.aemeasurable (by fun_prop)] at he
  exact he

theorem output_le (p : Factor × Factor) : (output p:ℝ) ≤ 1 - (p.2:ℝ) := by
  have hu : (p.1:ℝ) ≤ z p := by
    unfold z
    linarith only [mul_le_of_le_one_left p.2.2.1.le p.1.2.2]
  exact (div_le_iff₀ (z_pos p)).mpr <| (mul_le_mul_of_nonneg_right hu
    (sub_nonneg.mpr p.2.2.2)).trans_eq (mul_comm _ _)

theorem moment_bounds (ν : Survey) (j : ℕ) : moment ν j ∈ Icc (0:ℝ) 1 := by
  refine ⟨ThreeSat.Stability.moment_nonneg _ _,?_⟩
  rw [← (expectation ν j).eq]
  have h := integral_mono (expectation ν j).integrable
      (integrable_const (1:ℝ)) (fun x => pow_le_one₀ x.2.1 x.2.2.le)
  simpa using h

theorem moment_pos (ha : Admissible ν) (j : ℕ) : 0 < moment ν j := by
  have h := (convexOn_pow (𝕜:=ℝ) j).map_integral_le (by fun_prop) isClosed_Ici
    (μ:=(ν : Measure Message)) (f:=fun x : Message => (x:ℝ))
    (ae_of_all _ (fun x => x.2.1)) (by simpa using (expectation ν 1).integrable)
    (expectation ν j).integrable
  exact (pow_pos ha.1 j).trans_le h

theorem update_finite (hc : 0 ≤ c) (hi : Integrable clauseLog (triples ν)) :
    Integrable clauseLog (triples (update c ν)) := by
  apply log_of_series
  apply Summable.of_nonneg_of_le _ _ (site_sum ν hc (site_of_clause hi c).1).summable
  · exact fun j => div_nonneg (pow_nonneg (moment_bounds _ _).1 _) (by positivity)
  intro j
  apply div_le_div_of_nonneg_right _ (by positivity)
  have he : moment (update c ν) (j+1) ≤ field c ν (j+1) :=
    (update_mean c ν _).mono ((sign_mean hc ν _).snd (signs ν (rate c)))
      (fun p => pow_le_pow_left₀ (output p).2.1 (output_le p) _)
  rw [pow_succ _ 2]
  exact (mul_le_of_le_one_right (sq_nonneg _) (moment_bounds _ _).2).trans
    (pow_le_pow_left₀ (moment_bounds _ _).1 he _)

theorem moment_ext (h : ∀ j, moment ν j = moment ξ j) : ν = ξ := by
  let i : Message → ThreeSat.Weak.UnitInterval := inclusion Ico_subset_Icc_self
  have hi : Measurable i := measurable_inclusion _
  haveI : IsProbabilityMeasure ((ν : Measure Message).map i) :=
    Measure.isProbabilityMeasure_map hi.aemeasurable
  haveI : IsProbabilityMeasure ((ξ : Measure Message).map i) :=
    Measure.isProbabilityMeasure_map hi.aemeasurable
  have H (μ : Survey) (j : ℕ) :
      (∫ x, ThreeSat.Weak.powers.funs j x ∂(μ : Measure Message).map i) = moment μ j := by
    rw [integral_map hi.aemeasurable
      (ThreeSat.Weak.powers.cont j).measurable.aestronglyMeasurable]
    rfl
  have e : (ν : Measure Message).map i = (ξ : Measure Message).map i :=
    ThreeSat.Weak.powers.ext (fun j => by rw [H,H,h])
  have e' := congrArg (Measure.map (fun x : ThreeSat.Weak.UnitInterval => (x:ℝ))) e
  rw [Measure.map_map measurable_subtype_coe hi,Measure.map_map measurable_subtype_coe hi] at e'
  change (ν : Measure Message).map Subtype.val = (ξ : Measure Message).map Subtype.val at e'
  apply ProbabilityMeasure.toMeasure_injective
  have he : MeasurableEmbedding (fun x : Message => (x:ℝ)) :=
    MeasurableEmbedding.subtype_coe measurableSet_Ico
  exact (he.comap_map _).symm.trans ((congrArg (Measure.comap _) e').trans (he.comap_map _))

end Random3SAT.Optimal
