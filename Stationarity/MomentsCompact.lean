module
public import Stationarity.Moments
import all Stationarity.Moments
public import Mathlib.MeasureTheory.Measure.ProbabilityMeasure
public import Mathlib.MeasureTheory.Integral.RieszMarkovKakutani.Real
@[expose] public section


/-!
# Compactness in Lemma 6.1

The product compactness and Riesz representation argument is adapted from
`ThreeSat/WeakLaw.lean` in the workspace. Its realization here is explicitly
continuous and onto the probability measures with the weak topology.
-/
open MeasureTheory Set Topology Filter
open scoped CompactlySupported

namespace Stationarity
noncomputable section
namespace TestLaw

variable (X : Type*) [TopologicalSpace X] [CompactSpace X]
def states : Set (C(X,ℝ) → ℝ) :=
  {u | ∀ f, u f ∈ Icc (-‖f‖) ‖f‖} ∩
  {u | ∀ f g : C(X,ℝ), u (f+g) = u f + u g} ∩
  {u | ∀ (c : ℝ) f, u (c • f) = c * u f} ∩
  {u | ∀ f : C(X,ℝ), 0 ≤ f → 0 ≤ u f} ∩
  {u | u 1 = 1}

abbrev Law := ↥(states X)

instance : CompactSpace (Law X) := by
  apply isCompact_iff_compactSpace.mp
  unfold states
  refine ((((isCompact_pi_infinite (s := fun f : C(X,ℝ) => Icc (-‖f‖) ‖f‖)
    (fun _ => isCompact_Icc)).inter_right ?_).inter_right ?_).inter_right ?_).inter_right ?_
  · simp only [setOf_forall]
    exact isClosed_iInter fun f => isClosed_iInter fun g =>
      isClosed_eq (continuous_apply _) ((continuous_apply f).add (continuous_apply g))
  · simp only [setOf_forall]
    exact isClosed_iInter fun c => isClosed_iInter fun f =>
      isClosed_eq (continuous_apply _) (continuous_const.mul (continuous_apply _))
  · simp only [setOf_forall]
    exact isClosed_iInter fun f => isClosed_iInter fun _ =>
      isClosed_le continuous_const (continuous_apply _)
  · exact isClosed_eq (continuous_apply _) continuous_const

variable {X}
def lin (p : Law X) : C(X,ℝ) →ₗ[ℝ] ℝ where
  toFun := p.val
  map_add' := p.property.1.1.1.2
  map_smul' := p.property.1.1.2

variable [T2Space X] [MeasurableSpace X] [BorelSpace X]
def ofMeasure (μ : Measure X) [IsProbabilityMeasure μ] : Law X := by
  let L : C(X,ℝ) → ℝ := fun f => ∫ x, f x ∂μ
  have hi (f : C(X,ℝ)) : Integrable f μ :=
    f.continuous.integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace _)
  refine ⟨L, ⟨⟨⟨⟨?_, ?_⟩, ?_⟩, ?_⟩, ?_⟩⟩
  · intro f
    have hu := integral_mono (hi f) (integrable_const ‖f‖) (fun x =>
      (le_abs_self (f x)).trans (by simpa only [Real.norm_eq_abs] using f.norm_coe_le_norm x))
    have hl := integral_mono (integrable_const (-‖f‖)) (hi f) (fun x =>
      (abs_le.mp (by simpa only [Real.norm_eq_abs] using f.norm_coe_le_norm x)).1)
    simp only [integral_const, measureReal_univ_eq_one, one_smul] at hu hl
    exact ⟨hl,hu⟩
  · intro f g
    exact integral_add (hi f) (hi g)
  · intro c f
    exact integral_const_mul _ _
  · intro f hf
    exact integral_nonneg (fun x => hf x)
  · change (∫ _ : X, (1:ℝ) ∂μ) = 1
    simp

def compactLin (p : Law X) : C_c(X,ℝ) →ₗ[ℝ] ℝ where
  toFun f := lin p f.toContinuousMap
  map_add' f g := (lin p).map_add f.toContinuousMap g.toContinuousMap
  map_smul' c f := (lin p).map_smul c f.toContinuousMap

omit [T2Space X] [MeasurableSpace X] [BorelSpace X] in
theorem compactPos (p : Law X) (f : C_c(X,ℝ)) (hf : 0 ≤ f) :
    0 ≤ compactLin p f := p.property.1.2 f.toContinuousMap hf

def measure (p : Law X) := RealRMK.rieszMeasure (PositiveLinearMap.mk₀ (compactLin p) (compactPos p))

theorem represents (p : Law X) (f : C(X,ℝ)) :
    (∫ x, f x ∂(measure p)) = lin p f :=
  RealRMK.integral_rieszMeasure (PositiveLinearMap.mk₀ (compactLin p) (compactPos p)) ⟨f,HasCompactSupport.of_compactSpace _⟩

instance (p : Law X) : IsProbabilityMeasure (measure p) := by
  have h : (∫ _ : X, (1:ℝ) ∂(measure p)) = 1 := (represents p 1).trans p.property.2
  rw [integral_const, smul_eq_mul, mul_one, Measure.real] at h
  have hne : measure p univ ≠ ⊤ := by intro e; simp [e] at h
  have he := congrArg ENNReal.ofReal h
  rw [ENNReal.ofReal_toReal hne, ENNReal.ofReal_one] at he
  exact ⟨he⟩

def realize (p : Law X) : ProbabilityMeasure X := ⟨measure p, inferInstance⟩

theorem continuous_realize : Continuous (realize (X := X)) := by
  apply continuous_iff_continuousAt.mpr
  intro p
  apply ProbabilityMeasure.tendsto_iff_forall_integral_tendsto.mpr
  intro f
  have he (q : Law X) :
      (∫ x, f x ∂(realize q : Measure X)) = q.val f.toContinuousMap :=
    represents q f.toContinuousMap
  simp only [he]
  exact ((continuous_apply f.toContinuousMap).comp continuous_subtype_val).tendsto p

theorem surj_realize [HasOuterApproxClosed X] : Function.Surjective (realize (X := X)) := by
  intro μ
  refine ⟨ofMeasure (μ : Measure X), ProbabilityMeasure.toMeasure_injective ?_⟩
  apply ext_of_forall_integral_eq_of_IsFiniteMeasure
  intro f
  exact represents (ofMeasure (μ : Measure X)) f.toContinuousMap

theorem compact_probs [HasOuterApproxClosed X] :
    IsCompact (univ : Set (ProbabilityMeasure X)) := by
  have hh := isCompact_univ.image (continuous_realize (X := X))
  rwa [image_univ, (surj_realize (X := X)).range_eq] at hh
end TestLaw

abbrev UnitI := Set.Icc (0 : ℝ) 1

/-- A fixed prior marginal and calibration, expressed with moment tests. -/
def admissible (ρ : ProbabilityMeasure UnitI) : Set (ProbabilityMeasure Square) :=
  {μ | (μ : Measure Square).map Prod.fst = (ρ : Measure UnitI) ∧ Calibrated (μ : Measure Square)}

theorem continuous_mixedMoment (n l : ℕ) :
    Continuous (fun μ : ProbabilityMeasure Square => mixedMoment (μ : Measure Square) n l) := by
  let f : C(Square, ℝ) := ⟨fun p => (p.2 : ℝ) ^ n * (p.1 : ℝ) ^ l,
    ((continuous_subtype_val.comp continuous_snd).pow n).mul
      ((continuous_subtype_val.comp continuous_fst).pow l)⟩
  exact ProbabilityMeasure.continuous_integral_boundedContinuousFunction
    (BoundedContinuousFunction.mkOfCompact f)

theorem closed_admissible (ρ : ProbabilityMeasure UnitI) : IsClosed (admissible ρ) := by
  have hf : Continuous (fun μ : ProbabilityMeasure Square =>
      μ.map (measurable_fst.aemeasurable : AEMeasurable (Prod.fst : Square → UnitI) μ)) :=
    ProbabilityMeasure.continuous_map continuous_fst
  have hclosed := isClosed_eq hf (continuous_const (y := ρ))
  have prior : IsClosed {μ : ProbabilityMeasure Square |
      (μ : Measure Square).map Prod.fst = (ρ : Measure UnitI)} := by
    have he (μ : ProbabilityMeasure Square) :
        (μ : Measure Square).map Prod.fst = (ρ : Measure UnitI) ↔
          μ.map (measurable_fst.aemeasurable : AEMeasurable (Prod.fst : Square → UnitI) μ) = ρ :=
      by
        constructor
        · intro h
          apply ProbabilityMeasure.toMeasure_injective
          exact h
        · intro h
          rw [← h, ProbabilityMeasure.toMeasure_map]
    simp only [he]
    exact hclosed
  apply prior.inter
  change IsClosed {μ : ProbabilityMeasure Square | ∀ l, mixedMoment (μ : Measure Square) 1 l =
    mixedMoment (μ : Measure Square) 0 (l + 1)}
  simp only [setOf_forall]
  exact isClosed_iInter fun l =>
    isClosed_eq (continuous_mixedMoment 1 l) (continuous_mixedMoment 0 (l+1))

theorem compact_admissible (ρ : ProbabilityMeasure UnitI) : IsCompact (admissible ρ) :=
  TestLaw.compact_probs.of_isClosed_subset (closed_admissible ρ) (subset_univ _)

theorem nonempty_admissible (ρ : ProbabilityMeasure UnitI) : (admissible ρ).Nonempty := by
  let diag : UnitI → Square := fun x => (x,x)
  have hd : Measurable diag := measurable_id.prodMk measurable_id
  refine ⟨ρ.map hd.aemeasurable, ?_, ?_⟩
  · rw [ProbabilityMeasure.toMeasure_map, Measure.map_map measurable_fst hd]
    exact Measure.map_id'
  · intro l
    have hc (n l : ℕ) : Continuous (fun p : Square => (p.2 : ℝ) ^ n * (p.1 : ℝ) ^ l) :=
      ((continuous_subtype_val.comp continuous_snd).pow n).mul
        ((continuous_subtype_val.comp continuous_fst).pow l)
    rw [mixedMoment, mixedMoment, ProbabilityMeasure.toMeasure_map,
      integral_map hd.aemeasurable (hc 1 l).aestronglyMeasurable,
      integral_map hd.aemeasurable (hc 0 (l+1)).aestronglyMeasurable]
    simp only [diag,pow_zero,pow_one,pow_succ',one_mul,mul_one]

theorem exists_admissible_max (ρ : ProbabilityMeasure UnitI)
    (score : ProbabilityMeasure Square → ℝ) (hc : ContinuousOn score (admissible ρ)) :
    ∃ μ ∈ admissible ρ, ∀ ν ∈ admissible ρ, score ν ≤ score μ := by
  obtain ⟨μ,hμ,hmax⟩ := (compact_admissible ρ).exists_isMaxOn (nonempty_admissible ρ) hc
  exact ⟨μ,hμ,fun _ hν => hmax hν⟩

end
end Stationarity
