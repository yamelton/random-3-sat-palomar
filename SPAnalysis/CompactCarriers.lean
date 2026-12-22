module
public import SPAnalysis.DensityPanels
import all SPAnalysis.DensityPanels
public import SPAnalysis.CompactLaws
import all SPAnalysis.CompactLaws
public import Mathlib.MeasureTheory.Measure.Portmanteau
@[expose] public section


noncomputable section
open MeasureTheory Filter Set
open scoped ENNReal NNReal Topology

namespace SurveyPropagation

private abbrev ClosedMessage := Icc (0:ℝ) 1
private def includeMessage (r : Message) : ClosedMessage := ⟨r, r.2.1, r.2.2.le⟩
private theorem measurable_include : Measurable includeMessage :=
  measurable_subtype_coe.subtype_mk
private def compactifyLaw (x : Law) : ProbabilityMeasure ClosedMessage :=
  x.map includeMessage

private def reset (r : ClosedMessage) : Message :=
  ⟨if (r:ℝ) < 1 then r.val else 0, by
    split_ifs with hr
    · exact ⟨r.2.1,hr⟩
    · norm_num⟩

private theorem reset_measurable : Measurable reset := by
  apply Measurable.subtype_mk
  exact measurable_subtype_coe.ite (measurableSet_lt measurable_subtype_coe measurable_const)
    measurable_const

private theorem closed_limit_no_atom {seq : ℕ → Law} (M : ℝ)
    (cap : ∀ n, finiteInverse (seq n) ∧ inverseMoment (seq n) ≤ M)
    {ν : ProbabilityMeasure ClosedMessage}
    (lim : Tendsto (compactifyLaw ∘ seq) atTop (𝓝 ν)) :
    (ν : Measure ClosedMessage) {r | ¬(r:ℝ) < 1} = 0 := by
  have bounded (a : ℝ) (ha : 0 < a) :
      (ν : Measure ClosedMessage) {r | ¬(r:ℝ)<1} ≤ ENNReal.ofReal (a*M) := by
    let U : Set ClosedMessage := {r | 1-a < (r:ℝ)}
    have hu : IsOpen U := isOpen_lt continuous_const continuous_subtype_val
    have sub : {r : ClosedMessage | ¬ (r:ℝ)<1} ⊆ U := by
      intro r h
      change 1-a < (r:ℝ)
      have : 1 ≤ (r:ℝ) := le_of_not_gt h
      linarith
    refine (measure_mono sub).trans ((ProbabilityMeasure.le_liminf_measure_open_of_tendsto lim hu).trans ?_)
    apply liminf_le_of_frequently_le'
    apply Filter.Eventually.frequently
    apply Filter.Eventually.of_forall
    intro n
    change (compactifyLaw (seq n) : Measure ClosedMessage) U ≤ _
    rw [compactifyLaw, ProbabilityMeasure.map_apply' _ measurable_include.aemeasurable hu.measurableSet]
    have tail := inverse_tail_probability (seq n) (cap n).1 M (cap n).2 ha
    refine (measure_mono (show includeMessage ⁻¹' U ⊆ {r : Message | 1-a ≤ (r:ℝ)} from
      fun r (h : 1-a < (r:ℝ)) => h.le)).trans ?_
    rw [← ofReal_measureReal]
    exact ENNReal.ofReal_le_ofReal tail
  have decay := tendsto_pow_atTop_nhds_zero_of_lt_one (by norm_num : (0:ℝ) ≤ 1/2)
    (by norm_num : (1/2:ℝ)<1)
  have hz := ENNReal.continuous_ofReal.continuousAt.tendsto.comp (decay.mul_const M)
  apply le_zero_iff.mp
  apply le_of_tendsto_of_tendsto' tendsto_const_nhds (by simpa using hz)
  intro n
  simpa [Function.comp_def, one_div] using bounded ((1/2)^n) (by positivity)

private def resetLaw (ν : ProbabilityMeasure ClosedMessage) : Law :=
  ν.map reset

private theorem include_reset_eq {ν : ProbabilityMeasure ClosedMessage}
    (h : (ν : Measure ClosedMessage) {r | ¬(r:ℝ)<1}=0) :
    compactifyLaw (resetLaw ν) = ν := by
  apply ProbabilityMeasure.toMeasure_injective
  simp only [compactifyLaw, resetLaw, ProbabilityMeasure.toMeasure_map]
  rw [Measure.map_map measurable_include reset_measurable]
  have e : includeMessage ∘ reset =ᵐ[(ν : Measure ClosedMessage)] id := by
    have h' : ∀ᵐ (r : ClosedMessage) ∂(ν : Measure ClosedMessage), (r:ℝ) < 1 := ae_iff.mpr h
    filter_upwards [h'] with x hx
    exact Subtype.ext (by simp [includeMessage,reset,hx])
  rw [Measure.map_congr e, Measure.map_id]

private theorem tendsto_law_of_compactify {seq : ℕ → Law} {x : Law}
    (lim : Tendsto (compactifyLaw ∘ seq) atTop (𝓝 (compactifyLaw x))) :
    Tendsto seq atTop (𝓝 x) := by
  apply tendsto_of_forall_isOpen_le_liminf_nat
  intro G hG
  obtain ⟨U, hU, rfl⟩ := isOpen_induced_iff.mp hG
  let V : Set ClosedMessage := Subtype.val ⁻¹' U
  have op : IsOpen V := hU.preimage continuous_subtype_val
  have e := ProbabilityMeasure.le_liminf_measure_open_of_tendsto lim op
  change ((compactifyLaw x : ProbabilityMeasure ClosedMessage) : Measure ClosedMessage) V ≤
    atTop.liminf (fun n => ((compactifyLaw (seq n) : ProbabilityMeasure ClosedMessage) : Measure ClosedMessage) V) at e
  simp only [compactifyLaw,ProbabilityMeasure.map_apply' _ measurable_include.aemeasurable op.measurableSet] at e
  let B : Set Message := Subtype.val ⁻¹' U
  change x B ≤ atTop.liminf (fun n => (seq n) B)
  have eqL : ENNReal.ofNNReal (atTop.liminf (fun n => (seq n) B)) =
      atTop.liminf (fun n => ((seq n : Law) : Measure Message) B) := by
    simp_rw [← ProbabilityMeasure.ennreal_coeFn_eq_coeFn_toMeasure]
    exact Monotone.map_liminf_of_continuousAt (F := atTop) ENNReal.coe_mono (fun n => (seq n) B)
      ENNReal.continuous_coe.continuousAt (isBoundedUnder_of ⟨1, by simp⟩ |>.isCoboundedUnder_ge)
      ⟨0, by simp⟩
  apply ENNReal.coe_le_coe.mp
  rw [eqL, ProbabilityMeasure.ennreal_coeFn_eq_coeFn_toMeasure]
  exact e


/-- Uniform inverse moments prevent escape to the missing endpoint of the
message interval. This suffices for weak compactness on any closed carrier. -/
private theorem closed_carrier_compact_of_interval (hcompact :
    IsCompact (univ : Set (ProbabilityMeasure ClosedMessage))) (S : Set Law)
    (hS : IsClosed S) (M : ℝ) (cap : ∀ x ∈ S, finiteInverse x ∧ inverseMoment x ≤ M) :
    IsCompact S := by
  letI : MetricSpace Law := TopologicalSpace.metrizableSpaceMetric Law
  apply IsSeqCompact.isCompact
  intro seq hs
  obtain ⟨ν, _, φ, mono, lim⟩ := hcompact.tendsto_subseq
    (x := fun n => compactifyLaw (seq n)) (fun _ => mem_univ _)
  have cap' (n : ℕ) := cap (seq (φ n)) (hs _)
  have noAtom := closed_limit_no_atom M cap' lim
  have converge : Tendsto (seq ∘ φ) atTop (𝓝 (resetLaw ν)) := by
    apply tendsto_law_of_compactify
    rw [include_reset_eq noAtom]
    exact lim
  exact ⟨_, hS.mem_of_tendsto converge (Eventually.of_forall fun n => hs (φ n)),
    φ, mono, converge⟩

/-- An inverse-moment bound gives compactness in the original, half-open
message space for any weakly closed set of laws. -/
theorem closed_carrier_compact (S : Set Law) (hS : IsClosed S) (M : ℝ)
    (cap : ∀ x ∈ S, finiteInverse x ∧ inverseMoment x ≤ M) : IsCompact S :=
  closed_carrier_compact_of_interval (compact_probability_on_compact ClosedMessage) S hS M cap

theorem Common.compact_inClass (k : ℕ) : IsCompact {x : Law | Common.inClass k x} :=
  closed_carrier_compact _ (Common.closed_inClass k) (11/4)
    (fun _ hx => ⟨hx.2.2.1,hx.2.2.2⟩)

end SurveyPropagation
