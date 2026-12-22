module
public import Stationarity.Maximizers
import all Stationarity.Maximizers
public import Stationarity.Calibration
import all Stationarity.Calibration
@[expose] public section


/-!
The endpoints in terms of actual measures. At the top of the comparison
the polar estimate is supplied as a strict contraction of the exact tangent
cost. The score for the endpoints is normalized to zero at the crossing.
-/

open Filter MeasureTheory Set
noncomputable section
namespace Stationarity

def silent (ρ : ProbabilityMeasure UnitI) : Law :=
  ρ.map (show Measurable (fun x : UnitI => (x,x)) from
    measurable_id.prodMk measurable_id).aemeasurable

def perfect (ρ : ProbabilityMeasure UnitI) : Law :=
  ⟨bitReport (silent ρ : Measure Square) priorCoord, inferInstance⟩

def RevealsNothing (Q : Law) := ∀ᵐ p ∂(Q : Measure Square), p.2 = p.1
def RevealsBit (Q : Law) := ∀ᵐ p ∂(Q : Measure Square), p.2 = (0:UnitI) ∨ p.2 = 1

variable {ρ : ProbabilityMeasure UnitI} {Q : Law}

theorem silent_ae (ρ : ProbabilityMeasure UnitI) : RevealsNothing (silent ρ) := by
  unfold RevealsNothing silent
  have hd : Measurable (fun x : UnitI => (x,x)) := measurable_id.prodMk measurable_id
  have he : MeasurableSet {p : Square | p.2 = p.1} :=
    (isClosed_eq continuous_snd continuous_fst).measurableSet
  rw [ProbabilityMeasure.toMeasure_map, ae_map_iff hd.aemeasurable he]
  exact Eventually.of_forall fun _ => rfl

theorem silent_admissible (ρ : ProbabilityMeasure UnitI) : silent ρ ∈ admissible ρ := by
  constructor
  · have hd : Measurable (fun x : UnitI => (x,x)) := measurable_id.prodMk measurable_id
    rw [silent,ProbabilityMeasure.toMeasure_map, Measure.map_map measurable_fst hd]
    exact Measure.map_id'
  · intro l
    apply integral_congr_ae
    filter_upwards [silent_ae ρ] with p hp
    simp [hp, pow_succ', mixedMoment]

theorem perfect_admissible (ρ : ProbabilityMeasure UnitI) : perfect ρ ∈ admissible ρ :=
  ⟨(prior_bitReport _ priorCoord).trans (silent_admissible ρ).1, bitReport_calibrated _⟩

theorem perfect_ae (ρ : ProbabilityMeasure UnitI) : RevealsBit (perfect ρ) := by
  change ∀ᵐ p ∂bitReport (silent ρ : Measure Square) priorCoord,
    p.2 = (0:UnitI) ∨ p.2 = 1
  let g := fun p : Square => (p.2:ℝ) * (1-(p.2:ℝ))
  have hg : Continuous g := by unfold g; fun_prop
  have h0 : ∫ p, g p ∂bitReport (silent ρ : Measure Square) priorCoord = 0 := by
    rw [integral_bitReport _ _ _ hg]
    simp [g]
  have hn : 0 ≤ g := fun p => mul_nonneg p.2.property.1 (sub_nonneg.mpr p.2.property.2)
  have he := (integral_eq_zero_iff_of_nonneg hn
      (hg.integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace _))).mp h0
  filter_upwards [he] with p hp
  rcases mul_eq_zero.mp hp with h|h
  · exact Or.inl (Subtype.ext h)
  · exact Or.inr (Subtype.ext (sub_eq_zero.mp h).symm)

theorem prior_moment_eq {R : Law} (hQ : Q ∈ admissible ρ) (hR : R ∈ admissible ρ)
    (l : ℕ) : mixedMoment (Q : Measure Square) 0 l = mixedMoment (R : Measure Square) 0 l := by
  let f := fun t : UnitI => (t : ℝ)^l
  have hc : Continuous f := continuous_subtype_val.pow _
  have he := congrArg (fun m => ∫ t, f t ∂m) (hQ.1.trans hR.1.symm)
  simp only [integral_map measurable_fst.aemeasurable hc.aestronglyMeasurable] at he
  simpa only [mixedMoment,pow_zero,one_mul,f] using he

theorem silent_moment (h : RevealsNothing Q) (i : Index) :
    moment Q i = mixedMoment (Q : Measure Square) 0 (i.1 + 2 + i.2) := by
  apply integral_congr_ae
  filter_upwards [h] with p hp
  simp [hp, pow_add]

theorem perfect_moment (hc : Calibrated (Q : Measure Square)) (h : RevealsBit Q)
    (i : Index) : moment Q i = mixedMoment (Q : Measure Square) 0 (i.2+1) := by
  rw [← hc i.2]
  apply integral_congr_ae
  filter_upwards [h] with p hp
  rcases hp with he|he <;> simp [he]

theorem silent_iff (hQ : Q ∈ admissible ρ) : Q = silent ρ ↔ RevealsNothing Q := by
  refine ⟨fun h => h.symm ▸ silent_ae ρ, fun h => ?_⟩
  apply moment_ext hQ (silent_admissible ρ)
  funext i
  rw [silent_moment h, silent_moment (silent_ae ρ)]
  exact prior_moment_eq hQ (silent_admissible ρ) _

theorem perfect_iff (hQ : Q ∈ admissible ρ) : Q = perfect ρ ↔ RevealsBit Q := by
  refine ⟨fun h => h.symm ▸ perfect_ae ρ, fun h => ?_⟩
  apply moment_ext hQ (perfect_admissible ρ)
  funext i
  rw [perfect_moment hQ.2 h, perfect_moment (perfect_admissible ρ).2 (perfect_ae ρ)]
  exact prior_moment_eq hQ (perfect_admissible ρ) _

/-- At the two endpoints the consistency bracket has no residual log
cost in the first case, and the negative prior log in the second. -/
def bracket (p y : ℝ) : ℝ := y * Real.log y / p - Real.log p

theorem bracket_silent (p : ℝ) : bracket p p = 0 := by
  by_cases hp : p = 0
  · simp [bracket, hp]
  unfold bracket
  rw [mul_comm, mul_div_cancel_right₀ _ hp, sub_self]

theorem bracket_perfect (p y : ℝ) (hy : y = 0 ∨ y = 1) :
    bracket p y = -Real.log p := by
  rcases hy with rfl|rfl <;> simp [bracket]

theorem polar_strict {r Δ : ℝ} {a c : Index → ℝ} (P : Comparison 2 r momentWeight a c a Δ)
    (hr : 0 < r) (ha : ∀ i, 0 ≤ a i) (hc : ∀ i, 0 ≤ c i)
    {q : ℝ} (hq : q < 1)
    (hp : P.site.remainder ≤ q * ∑' i, r*momentWeight i*gap 2 (a i) (c i))
    (hne : c ≠ a) : Δ < 0 := by
  obtain ⟨i,hi⟩ := Function.ne_iff.mp hne
  have h := P.anchored.summable.tsum_pos (fun j => mul_nonneg
    (mul_pos hr (momentWeight_pos j)).le (gap_nonneg 2 (ha j) (hc j))) i
    (mul_pos (mul_pos hr (momentWeight_pos i))
      (gap_pos (by decide) (ha i) (hc i) hi.symm))
  have hl := hp.trans_lt (mul_lt_of_lt_one_left h hq)
  rw [P.anchored.tsum_eq] at hl
  linarith

end Stationarity

