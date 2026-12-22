module
public import MeasurePort
public import ThreeSat.Gain.Site
import all ThreeSat.Gain.Site
public import ThreeSat.Weak.Cube
import all ThreeSat.Weak.Cube
@[expose] public section


/-! Compactify the prior coordinate once. The limit has the
prescribed marginal, so it puts zero mass on the added face. -/
open MeasureTheory Filter Finset ThreeSat.Discrete Real ThreeSat.Network
open ThreeSat.Survey ThreeSat.Limits
open scoped Classical Topology NNReal
noncomputable section

namespace ThreeSat.Gain

open ThreeSat.Info

open ThreeSat.Path

open Tree Stability
abbrev Cube := Weak.Square

def includeRate (x : Rate) : Posterior := ⟨x.val,rate_valid x⟩
def close (p : Reading) : Cube := (includeRate p.1,p.2)
def recover (x : Posterior) : Rate :=
  if h : x.val < 1 then ⟨x.val,x.2.1,h⟩ else default
def recoverPair (z : Cube) : Reading := (recover z.1,z.2)

@[fun_prop] theorem incl_meas : Measurable includeRate := by unfold includeRate; fun_prop
@[fun_prop] theorem close_meas : Measurable close := by unfold close; fun_prop
@[fun_prop] theorem recover_meas : Measurable recover := by
  let s := {x : Posterior | x.val < 1}
  let f (z : s) : Rate := ⟨z.val.val,z.val.2.1,z.2⟩
  have hf : Measurable f := by unfold f; fun_prop
  exact hf.dite (measurable_const (a := (default : Rate)))
    (show MeasurableSet s from measurableSet_lt measurable_subtype_coe measurable_const)
@[fun_prop] theorem pair_measurable : Measurable recoverPair := by unfold recoverPair; fun_prop

theorem recover_incl (x : Rate) : recover (includeRate x) = x := by
  rw [recover,dif_pos (show (includeRate x).val < 1 from x.2.2)]
  rfl

variable {T : Process} {P : ℕ → Law Reading} {μ : Measure Cube} [IsProbabilityMeasure μ]

def ClosedLimit (P : ℕ → Law Reading) (μ : Measure Cube) :=
  ∀ f : Cube → ℝ, Continuous f →
    Tendsto (fun n => ((P n).map close).E f) atTop (𝓝 (∫ x, f x ∂μ))

theorem marginal (h : ClosedLimit P μ)
    (hp : ∀ i, Tendsto (fun n => (empirical (P n)).b i) atTop (𝓝 (moment T.data.ν i))) :
    μ.map Prod.fst = T.data.ν.map includeRate := by
  haveI : IsProbabilityMeasure (μ.map Prod.fst) :=
    Measure.isProbabilityMeasure_map measurable_fst.aemeasurable
  haveI : IsProbabilityMeasure (T.data.ν.map includeRate) :=
    Measure.isProbabilityMeasure_map incl_meas.aemeasurable
  apply Weak.powers.ext
  intro i
  have hm := (Weak.powers.cont i).measurable
  rw [integral_map measurable_fst.aemeasurable hm.aestronglyMeasurable,
    integral_map incl_meas.aemeasurable hm.aestronglyMeasurable]
  have he := hp i
  simp only [b_empirical] at he
  exact tendsto_nhds_unique (h (fun p => p.1.val^i) (by fun_prop)) he

omit [IsProbabilityMeasure μ] in
theorem open_face (h : μ.map Prod.fst = T.data.ν.map includeRate) :
    (μ.map recoverPair).map Prod.fst = T.data.ν ∧
    (μ.map recoverPair).map close = μ := by
  constructor
  · rw [Measure.map_map measurable_fst pair_measurable]
    change μ.map (recover ∘ Prod.fst) = _
    rw [← Measure.map_map recover_meas measurable_fst,h,Measure.map_map recover_meas incl_meas,
      show recover ∘ includeRate = id from funext recover_incl,Measure.map_id]
  have he : ∀ᵐ z ∂μ.map Prod.fst, z.val < 1 := by
    rw [h,ae_map_iff incl_meas.aemeasurable
      (measurableSet_lt measurable_subtype_coe measurable_const)]
    exact ae_of_all _ fun x => x.2.2
  rw [Measure.map_map close_meas pair_measurable]
  refine Eq.trans (Measure.map_congr ?_) Measure.map_id
  filter_upwards [ae_of_ae_map measurable_fst.aemeasurable he] with z hz
  simp only [Function.comp_apply,close,recoverPair,recover,dif_pos hz,id_eq]
  rfl

theorem limit_experiment (h : ClosedLimit P μ)
    (hp : ∀ i, Tendsto (fun n => (empirical (P n)).b i) atTop (𝓝 (moment T.data.ν i))) :
    ∃ E : Experiment, E.prior = T.data.ν ∧ Converges (fun n => empirical (P n)) E := by
  obtain ⟨he,hh⟩ := open_face (marginal h hp)
  haveI : IsProbabilityMeasure (μ.map recoverPair) :=
    Measure.isProbabilityMeasure_map pair_measurable.aemeasurable
  refine ⟨ofPrior (μ.map recoverPair) he,he,fun i j => ?_⟩
  let g (p : Cube) := p.2.val^i * p.1.val^j
  have hg : Continuous g := by unfold g; fun_prop
  have hu : (ofPrior (μ.map recoverPair) he).c i j = ∫ z, g z ∂μ := by
    have hh' := integral_map (μ := μ.map recoverPair) close_meas.aemeasurable
      hg.measurable.aestronglyMeasurable
    rw [hh] at hh'
    exact hh'.symm
  simp only [c_empirical,hu]
  exact h g hg

theorem extract (hp : ∀ i, Tendsto (fun n => (empirical (P n)).b i)
    atTop (𝓝 (moment T.data.ν i))) :
    ∃ (m : ℕ → ℕ) (E : Experiment), StrictMono m ∧ E.prior = T.data.ν ∧
      Converges (fun n => empirical (P (m n))) E := by
  obtain ⟨ν,m,hm,hl⟩ := Weak.compact (fun n => (P n).map close)
  obtain ⟨E,he,hc⟩ := limit_experiment (P := P ∘ m) (μ := (ν : Measure Cube)) (T := T)
    hl (fun i => (hp i).comp hm.tendsto_atTop)
  exact ⟨m,E,hm,he,hc⟩

end ThreeSat.Gain
