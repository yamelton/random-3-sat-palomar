module
public import ThreeSat.Weak.Coordinates
import all ThreeSat.Weak.Coordinates
public import ThreeSat.Tree.Decay
import all ThreeSat.Tree.Decay
@[expose] public section


/-! Propagation of topological supports under independent sampling
and the compound Poisson law. -/
open MeasureTheory Filter Finset ThreeSat.Discrete Real TopologicalSpace
open scoped Classical Topology NNReal BoundedContinuousFunction
noncomputable section

namespace ThreeSat.Weak

open Tree Stability

open ProbabilityTheory
open scoped ENNReal

section
variable {Ω Γ : Type} [MeasurableSpace Ω] [TopologicalSpace Ω]
  [MeasurableSpace Γ] [TopologicalSpace Γ]
  {μ : Measure Ω} {ν : Measure Γ} {x : Ω} {y : Γ}

theorem support_map [OpensMeasurableSpace Ω] [BorelSpace Γ]
    {f : Ω → Γ} (hf : Continuous f) (h : x ∈ μ.support) :
    f x ∈ (μ.map f).support := by
  refine (Measure.mem_support_iff_forall _).mpr fun U hu => ?_
  obtain ⟨V,hv,hv',h'⟩ := mem_nhds_iff.mp hu
  refine lt_of_lt_of_le ?_ (measure_mono hv)
  rw [Measure.map_apply hf.measurable hv'.measurableSet]
  exact (Measure.mem_support_iff_forall _).mp h _ (hf.continuousAt (hv'.mem_nhds h'))

theorem support_product [SFinite ν] (hx : x ∈ μ.support) (hy : y ∈ ν.support) :
    (x,y) ∈ (μ.prod ν).support := by
  refine (Measure.mem_support_iff_forall _).mpr fun U hu => ?_
  obtain ⟨V,hv,W,hw,hh⟩ := mem_nhds_prod_iff.mp hu
  refine lt_of_lt_of_le ?_ (measure_mono hh)
  rw [Measure.prod_prod]
  exact ENNReal.mul_pos ((Measure.mem_support_iff_forall _).mp hx V hv).ne'
    ((Measure.mem_support_iff_forall _).mp hy W hw).ne'

theorem support_copies [IsProbabilityMeasure μ] {n : ℕ} {u : Fin n → Ω}
    (h : ∀ i, u i ∈ μ.support) : u ∈ (copies μ n).support := by
  refine (Measure.mem_support_iff_forall _).mpr fun U hu => ?_
  rw [nhds_pi] at hu
  obtain ⟨s,t,ht,hh⟩ := Filter.mem_pi'.mp hu
  refine lt_of_lt_of_le ?_ (measure_mono (show Set.univ.pi t ⊆ U from
    fun v hv => hh fun i _ => hv i (Set.mem_univ _)))
  rw [copies,Measure.pi_pi]
  exact pos_iff_ne_zero.mpr (prod_ne_zero_iff.mpr fun i _ =>
    ((Measure.mem_support_iff_forall _).mp (h i) _ (ht i)).ne')

theorem support_mix [IsProbabilityMeasure μ] [OpensMeasurableSpace Ω]
    [BorelSpace Γ] [SecondCountableTopology Ω]
    {r : ℝ≥0} (hr : 0 < (r:ℝ)) {Z : Output Ω Γ} (hz : ∀ n, Continuous (Z n))
    {n : ℕ} {u : Fin n → Ω} (h : ∀ i, u i ∈ μ.support) :
    Z n u ∈ (mix r μ Z).support := by
  refine (Measure.mem_support_iff_forall _).mpr fun U hu => ?_
  obtain ⟨V,hv,hv',h'⟩ := mem_nhds_iff.mp hu
  refine lt_of_lt_of_le ?_ (measure_mono hv)
  rw [mix_sum,Measure.sum_apply _ hv'.measurableSet]
  refine lt_of_lt_of_le ?_ (le_hasSum ENNReal.summable.hasSum n (fun _ _ => bot_le))
  rw [Measure.smul_apply,smul_eq_mul,poissonMeasure_singleton]
  exact ENNReal.mul_pos (ENNReal.ofReal_pos.mpr (by positivity)).ne' ((Measure.mem_support_iff_forall _).mp
    (support_map (hz n) (support_copies h)) V (hv'.mem_nhds h')).ne'

end

@[fun_prop] theorem strength_cont : Continuous strength := by unfold strength; fun_prop
@[fun_prop] theorem sign_cont (n : ℕ) : Continuous (signOutput n) := by
  unfold signOutput
  apply Continuous.subtype_mk
  fun_prop

@[fun_prop] theorem message_cont : Continuous message := by
  apply Continuous.subtype_mk
  unfold U root Stability.norm
  apply Continuous.div
  · fun_prop
  · fun_prop
  · exact fun p => (norm_pos p.1.2 p.2.2).ne'

end ThreeSat.Weak
