module
public import ThreeSat.Weak.Limit
import all ThreeSat.Weak.Limit
@[expose] public section


/-! Continuously varying bounded tests. No measurability is required
of the approximating functions on the finite laws. -/
open MeasureTheory Filter Finset ThreeSat.Discrete Real TopologicalSpace
open scoped Classical Topology NNReal BoundedContinuousFunction
noncomputable section

namespace ThreeSat.Weak

open scoped ENNReal

variable {Ω : Type} [TopologicalSpace Ω] {F : ℕ → Ω → ℝ} {f : Ω → ℝ} {B : ℝ}

structure Vary (F : ℕ → Ω → ℝ) (f : Ω → ℝ) (B : ℝ) : Prop where
  bound : ∀ n x, |F n x| ≤ B
  cont : Continuous f
  pass : ∀ {m : ℕ → ℕ} {u : ℕ → Ω} {x : Ω}, Tendsto m atTop atTop → Tendsto u atTop (𝓝 x) →
    Tendsto (fun n => F (m n) (u n)) atTop (𝓝 (f x))

namespace Vary
variable (h : Vary F f B)
include h

theorem limit (x : Ω) : Tendsto (fun n => F n x) atTop (𝓝 (f x)) :=
  h.pass tendsto_id tendsto_const_nhds

theorem norm (x : Ω) : |f x| ≤ B :=
  le_of_tendsto' (h.limit x).abs fun n => h.bound n x

theorem sub {m : ℕ → ℕ} (hm : Tendsto m atTop atTop) : Vary (F ∘ m) f B :=
  ⟨fun _ => h.bound _,h.cont,fun hu => h.pass (hm.comp hu)⟩

theorem through [FirstCountableTopology Ω] (x : Ω) :
    Tendsto (fun p : ℕ × Ω => F p.1 p.2) (atTop ×ˢ 𝓝 x) (𝓝 (f x)) := by
  apply Filter.tendsto_iff_seq_tendsto.mpr
  exact fun _ hu => h.pass (tendsto_fst.comp hu) (tendsto_snd.comp hu)

def bad (F : ℕ → Ω → ℝ) (f : Ω → ℝ) (ε : ℝ) (j : ℕ) :=
  closure {x | ∃ n ≥ j, ε < |F n x-f x|}

omit h in
theorem decreasing (F : ℕ → Ω → ℝ) (f : Ω → ℝ) (ε : ℝ) : Antitone (bad F f ε) :=
  fun _ _ ht => closure_mono fun _ ⟨n,hn,he⟩ => ⟨n,ht.trans hn,he⟩

theorem empty [FirstCountableTopology Ω] {ε : ℝ} (he : 0 < ε) :
    ⋂ j, bad F f ε j = ∅ := by
  refine Set.eq_empty_iff_forall_notMem.mpr fun x hx => ?_
  have ht := ((h.through x).sub ((h.cont.tendsto x).comp tendsto_snd)).abs
  obtain ⟨s,hs,t,ht',hu⟩ := mem_prod_iff.mp
    (ht.eventually_le_const (show |f x-f x| < ε by simpa))
  obtain ⟨j,hj⟩ := mem_atTop_sets.mp hs
  obtain ⟨y,hy,n,hn,hw⟩ := mem_closure_iff_nhds.mp (Set.mem_iInter.mp hx j) t ht'
  exact hw.not_ge (hu (a := (n,y)) ⟨hj n hn,hy⟩)

end Vary

variable [MeasurableSpace Ω] [MetrizableSpace Ω] [BorelSpace Ω]
  {P : ℕ → Law Ω} {μ : Measure Ω} [IsProbabilityMeasure μ]

theorem vanishing (h : Limit P μ) {s : ℕ → Set Ω} (hs : ∀ n, IsClosed (s n))
    (hm : Antitone s) (he : ⋂ j, s j = ∅) :
    Tendsto (fun n => (P n).measure (s n)) atTop (𝓝 0) := by
  have ht := tendsto_measure_iInter_atTop (μ := μ)
    (fun n => (hs n).measurableSet.nullMeasurableSet) hm ⟨0,measure_ne_top μ _⟩
  rw [he,measure_empty] at ht
  apply tendsto_order.mpr
  refine ⟨fun a ha => (not_lt_of_ge bot_le ha).elim,fun b hb => ?_⟩
  obtain ⟨j,hj⟩ := (ht.eventually_lt_const hb).exists
  have hh : limsup (fun n => (P n).measure (s j)) atTop ≤ μ (s j) :=
    ProbabilityMeasure.limsup_measure_closed_le_of_tendsto h (hs j)
  filter_upwards [eventually_ge_atTop j,eventually_lt_of_limsup_lt (hh.trans_lt hj)] with n hn hu
  exact lt_of_le_of_lt (measure_mono (hm hn)) hu

theorem mass_real (P : Law Ω) {s : Set Ω} (hs : MeasurableSet s) :
    (P.measure s).toReal = P.mass (fun x => x ∈ s) := by
  rw [← Measure.real,← integral_indicator_one hs,Law.integral_E]
  apply Law.E_congr; intro x
  by_cases hx : x ∈ s <;> simp [hx]

theorem Vary.error (hv : Vary F f B) (h : Limit P μ) :
    Tendsto (fun n => (P n).E (F n) - (P n).E f) atTop (𝓝 0) := by
  apply Metric.tendsto_nhds.mpr; intro ε hε
  let s := bad F f (ε/2)
  have he := vanishing h (s := s) (fun _ => isClosed_closure) (decreasing _ _ _)
    (hv.empty (by positivity))
  have hh : Tendsto (fun n => ε/2 + 2*B*((P n).measure (s n)).toReal) atTop (𝓝 (ε/2)) := by
    simpa using (((ENNReal.tendsto_toReal (by simp : (0:ℝ≥0∞) ≠ ⊤)).comp he).const_mul
      (2*B)).const_add (ε/2)
  filter_upwards [hh.eventually_lt_const (show ε/2 < ε by linarith)] with n hn
  rw [Real.dist_eq,sub_zero,← Law.E_sub]
  refine ((Law.E_abs _ _).trans ?_).trans_lt hn
  have hm : MeasurableSet (s n) := isClosed_closure.measurableSet
  rw [mass_real _ hm,Law.mass,← Law.E_scale,← (P n).E_const (ε/2),← Law.E_add]
  apply Law.E_mono; intro x
  by_cases hx : x ∈ s n
  · rw [ind_true hx,mul_one]
    exact (abs_sub _ _).trans (by linarith only [hv.norm x,hv.bound n x,hε])
  rw [ind_false hx,mul_zero,add_zero]
  exact le_of_not_gt fun hu => hx (subset_closure ⟨n,le_rfl,hu⟩)

theorem Limit.vary (h : Limit P μ) (hv : Vary F f B) :
    Tendsto (fun n => (P n).E (F n)) atTop (𝓝 (∫ x, f x ∂μ)) := by
  simpa only [zero_add,sub_add_cancel] using
    (hv.error h).add (h.integral hv.cont hv.norm)

end ThreeSat.Weak
