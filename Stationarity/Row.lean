module
public import Stationarity.Crossing
import all Stationarity.Crossing
public import Mathlib.MeasureTheory.Measure.GiryMonad
@[expose] public section


/-!
# An independent row, with random count

A row records the probability of at least one request. The complement
of this event is the product of all clause survival probabilities.
The count law is arbitrary and can be Poisson.
-/

open Filter MeasureTheory Set
namespace Stationarity
noncomputable section

def flipUnit (x : UnitI) : UnitI :=
  ⟨1-(x:ℝ), sub_nonneg.mpr x.property.2, sub_le_self _ x.property.1⟩

def flipPair (p : Square) : Square := (flipUnit p.1, flipUnit p.2)

theorem flipUnit_meas : Measurable flipUnit := by unfold flipUnit; fun_prop

theorem flipPair_meas : Measurable flipPair :=
  (flipUnit_meas.comp measurable_fst).prodMk (flipUnit_meas.comp measurable_snd)

def flipLaw (Q : Law) : Law := Q.map flipPair_meas.aemeasurable

theorem flipLaw_prior {Q R : Law}
    (h : (Q : Measure Square).map Prod.fst = (R : Measure Square).map Prod.fst) :
    (flipLaw Q : Measure Square).map Prod.fst = (flipLaw R : Measure Square).map Prod.fst := by
  have he := congrArg (fun m : Measure UnitI => m.map flipUnit) h
  dsimp only at he
  rw [Measure.map_map flipUnit_meas measurable_fst, Measure.map_map flipUnit_meas measurable_fst] at he
  unfold flipLaw
  rw [ProbabilityMeasure.toMeasure_map, ProbabilityMeasure.toMeasure_map,
    Measure.map_map measurable_fst flipPair_meas, Measure.map_map measurable_fst flipPair_meas]
  exact he

private theorem quiet_meas : MeasurableSet {x : Square | x.2 = x.1} :=
  (isClosed_eq continuous_snd continuous_fst).measurableSet

private theorem bits_meas : MeasurableSet {x : Square | x.2 = (0:UnitI) ∨ x.2 = (1:UnitI)} :=
  ((measurableSet_singleton (0:UnitI)).preimage measurable_snd).union
    ((measurableSet_singleton (1:UnitI)).preimage measurable_snd)

theorem RevealsNothing.flipLaw {Q : Law} (h : RevealsNothing Q) :
    RevealsNothing (Stationarity.flipLaw Q) := by
  rw [RevealsNothing, Stationarity.flipLaw, ProbabilityMeasure.toMeasure_map,
    ae_map_iff flipPair_meas.aemeasurable quiet_meas]
  exact h.mono fun _ he => congrArg flipUnit he

theorem RevealsBit.flipLaw {Q : Law} (h : RevealsBit Q) :
    RevealsBit (Stationarity.flipLaw Q) := by
  rw [RevealsBit, Stationarity.flipLaw, ProbabilityMeasure.toMeasure_map,
    ae_map_iff flipPair_meas.aemeasurable bits_meas]
  filter_upwards [h] with p hp
  rcases hp with hz|hz
  · exact Or.inr (Subtype.ext (by simp [flipPair,flipUnit,hz]))
  · exact Or.inl (Subtype.ext (by simp [flipPair,flipUnit,hz]))

/-- An empty row never requests. For n+1 clauses, take n+1 independent
products of d input pairs and then the complement of joint survival. -/
def fixedRow (d : ℕ) (Q : Law) : ℕ → Law
  | 0 => ⟨Measure.dirac ((0,0) : Square), inferInstance⟩
  | n+1 => let S := flipLaw (starClause (d-1) Q Q)
           flipLaw (starClause n S S)

theorem fixedRow_rule (d n : ℕ) : RowRule (fun Q => fixedRow d Q n) := by
  cases n with
  | zero =>
    constructor
    · intro A B _; rfl
    · intro Q _
      simp only [fixedRow, RevealsNothing, RevealsBit]
      change ∀ᵐ p : Square ∂(Measure.dirac ((0,0) : Square)), p.2 = p.1
      simp
    · intro Q _
      simp only [fixedRow, RevealsNothing, RevealsBit]
      change ∀ᵐ p : Square ∂(Measure.dirac ((0,0) : Square)), p.2 = (0:UnitI) ∨ p.2 = (1:UnitI)
      simp
  | succ n =>
    constructor
    · intro Q R h
      have he := flipLaw_prior (starClause_prior_eq h h (d-1))
      exact flipLaw_prior (starClause_prior_eq he he n)
    · intro Q h
      have he := (h.starClause h (d-1)).flipLaw
      exact (he.starClause he n).flipLaw
    · intro Q h
      have he := (h.starClause h (d-1)).flipLaw
      exact (he.starClause he n).flipLaw


def iidRow (counts : ProbabilityMeasure ℕ) (d : ℕ) (Q : Law) : Law :=
  ⟨(counts : Measure ℕ).bind (fun n => (fixedRow d Q n : Measure Square)), by
    constructor
    rw [Measure.bind_apply MeasurableSet.univ (measurable_of_countable _).aemeasurable]
    simp⟩

theorem iidRow_apply (counts : ProbabilityMeasure ℕ) (d : ℕ) (Q : Law)
    {s : Set Square} (hs : MeasurableSet s) :
    (iidRow counts d Q : Measure Square) s =
    ∫⁻ n, (fixedRow d Q n : Measure Square) s ∂(counts : Measure ℕ) :=
  Measure.bind_apply hs (measurable_of_countable _).aemeasurable

theorem iidRow_ae (counts : ProbabilityMeasure ℕ) (d : ℕ) (Q : Law)
    {P : Square → Prop} (hp : MeasurableSet {p | P p})
    (ha : ∀ n, ∀ᵐ p ∂(fixedRow d Q n : Measure Square), P p) :
    ∀ᵐ p ∂(iidRow counts d Q : Measure Square), P p := by
  rw [ae_iff, iidRow_apply counts d Q (show MeasurableSet {a | ¬P a} from hp.compl)]
  have hz (n : ℕ) : (fixedRow d Q n : Measure Square) {p | ¬P p} = 0 := ae_iff.mp (ha n)
  simp_rw [hz]
  simp

/-- Silence and full disclosure are preserved even at count zero. -/
theorem iidRow_rule (counts : ProbabilityMeasure ℕ) (d : ℕ) : RowRule (iidRow counts d) := by
  constructor
  · intro A B he
    ext s hs
    rw [Measure.map_apply measurable_fst hs, Measure.map_apply measurable_fst hs,
      iidRow_apply counts d A (hs.preimage measurable_fst),
      iidRow_apply counts d B (hs.preimage measurable_fst)]
    refine lintegral_congr_ae (Eventually.of_forall fun n => ?_)
    have hx := congrArg (fun m : Measure UnitI => m s) ((fixedRow_rule d n).prior he)
    simpa only [Measure.map_apply measurable_fst hs] using hx
  · intro Q hQ
    exact iidRow_ae counts d Q quiet_meas (fun n => (fixedRow_rule d n).silent hQ)
  · intro Q hQ
    exact iidRow_ae counts d Q bits_meas (fun n => (fixedRow_rule d n).perfect hQ)

end
end Stationarity
