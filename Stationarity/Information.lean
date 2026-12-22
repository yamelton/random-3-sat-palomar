module
public import Stationarity.Opposite
import all Stationarity.Opposite
public import Stationarity.Bootstrap
import all Stationarity.Bootstrap
public import Stationarity.LogTail
import all Stationarity.LogTail
public import Stationarity.Insertion
import all Stationarity.Insertion
@[expose] public section


/-!
Assembly of the revised sign-and-equality proof. The data types below
make the conditional nature of the result explicit. They retain the
actual analytic identities and symbolic inequalities to be supplied
for the specific random tree. They do not encode the desired conclusion.
-/
open Set MeasureTheory
noncomputable section
namespace Stationarity
open LogBound

/-- Inputs for the small-information case. H is H_a−H in the paper.
The parameter δ represents the slack converted to a diagonal shift.
No decimal values or range checks are instantiated here. -/
structure SmallCase (ρ : ProbabilityMeasure UnitI) (Q : Law) (r Δ H : ℝ) where
  P : Comparison 2 r momentWeight (moment (silent ρ)) (moment Q) (moment (silent ρ)) Δ
  D : SpectralData P.site
  finalSlope : FinalSlope P
  mean : 0 < priorPower Q 1
  -- The two one-sided estimates from conditioning on the opposite sign.
  atom : atomOne Q ≤ (3*r/2) * (atomOne Q)^2
  C : ℝ
  posC : 0 < C
  trunc : ∀ R B : ℝ, 0 < R → 0 < B →
    truncMean Q R ≤ C * (B + logTail Q B * truncMean Q R)
  -- The opposite-row log identity is only needed after finiteness.
  logRow : (∀ᵐ p ∂(Q : Measure Square), (p.2:ℝ) < 1) →
    Integrable (fun p : Square => logCost p.2) (Q : Measure Square) →
    logIncrease Q - (P.site.value 1 - P.site.value 0) = oppositeLog Q r
  f : Index → ℝ
  entropy : HasSum (fun i => momentWeight i * f i *
    changes (moment (silent ρ)) (moment Q) i) H
  -- The numerical work would have to provide these majorants and margins.
  U : Index → ℝ
  initialBound : ∀ i, moment Q i ≤ U i
  N : ℕ
  highOrder : U (N,0) < 1 / (3*r/2)
  T : ℝ
  Y : ℝ
  rows : Steps r T H (priorPower Q) f (moment (silent ρ)) U Y
  δ : ℝ
  hδ : 0 < δ
  low : U (0,0) - moment (silent ρ) (0,0) < 4*δ
  high : ∀ m : ℕ, 0 < m → logGamma (m+2)*Y*
    (1-priorPower Q (m+2)/priorPower Q 1) < 4*δ
  q : ℝ
  hq : 0 < q
  budget : q + δ*(3*r) ≤ 1
  -- The analytic input for the Hilbert-space representation and response.
  K : MomentSpace →L[ℝ] MomentSpace
  R : MomentSpace →L[ℝ] MomentSpace
  G : GramRepresentation D K r
  diag : ∀ (x : MomentSpace) i, (R x) i = Real.sqrt (moment (silent ρ) i) * x i
  insert : ScalarInsertion G R q
  x : MomentSpace
  coord : ∀ i, x i = Real.sqrt (momentWeight i) *
    (moment Q i ^ 2 - moment (silent ρ) i ^ 2)
  transform : ∀ᵐ z ∂D.μ, D.v z - D.u z = 3*r * G.U x z

variable {ρ : ProbabilityMeasure UnitI} {Q : Law} {r H Δ : ℝ}

theorem SmallCase.strict (S : SmallCase ρ Q r Δ H)
    (hr : 0 < r) (hQ : Q ∈ admissible ρ)
    (ht : ∀ᵐ p ∂(Q : Measure Square), (p.1:ℝ) < 1)
    (hi : Integrable (fun p : Square => (1 - (p.1:ℝ))⁻¹) (Q : Measure Square))
    (hne : Q ≠ silent ρ) : Δ < 0 := by
  have hatom : mixedMoment (Q : Measure Square) (S.N+2) 0 < 1 / (3*r/2) :=
    (S.initialBound (S.N,0)).trans_lt S.highOrder
  have hy := no_atom (by positivity) S.atom hatom
  have hl := report_log_integrable S.posC S.trunc
  have hrow := (actualLogRow ρ r (Q := Q) ⟨ht,hi⟩ hy hl).hasSum hQ
  rw [← S.logRow hy hl] at hrow
  have est := bounds_of_steps hQ ht hy hi hl S.P S.finalSlope S.D
    hrow S.entropy hr S.initialBound S.rows
  have cap := cap_of_bounds hQ S.mean est.2
    ((sub_le_sub_right (S.initialBound (0,0)) _).trans_lt S.low) S.high
  obtain ⟨b,hb,henv⟩ := silent_summable hQ ht hi
  have ha (i : Index) : moment (silent ρ) i ∈ Ioc (0:ℝ) 1 := by
    refine ⟨?_,(moment_unit _ i).2⟩
    rw [silent_prior hQ]
    exact prior_power_pos S.mean _
  exact silent_strict_of_scalar_insertion S.P S.finalSlope S.D hr ha b hb henv
    S.hδ cap S.K S.R S.G S.diag S.hq S.budget S.insert S.x S.coord S.transform
    (fun eq => hne (moment_ext hQ (silent_admissible ρ) eq))

structure PolarCase (ρ : ProbabilityMeasure UnitI) (Q : Law) (r Δ : ℝ) where
  P : Comparison 2 r momentWeight (moment (perfect ρ)) (moment Q) (moment (perfect ρ)) Δ
  q : ℝ
  lt : q < 1
  bound : P.site.remainder ≤ q * ∑' i, r*momentWeight i*
    gap 2 (moment (perfect ρ) i) (moment Q i)

theorem PolarCase.strict (S : PolarCase ρ Q r Δ) (hr : 0 < r)
    (hQ : Q ∈ admissible ρ) (hne : Q ≠ perfect ρ) : Δ < 0 :=
  polar_strict S.P hr (fun i => (moment_unit _ i).1) (fun i => (moment_unit _ i).1)
    S.lt S.bound (fun eq => hne (moment_ext hQ (perfect_admissible ρ) eq))

/-- The threshold proof needs the sign and equality characterization.
The interior and polarized estimates remain inputs, with arbitrary cuts.
The silent input is the one-step and row data rather than a sign bound. -/
theorem information_of_three_ranges {score : Law → ℝ} {T : Law → Law}
    (E : Experiment ρ 2 r score T)
    (zero_silent : score (silent ρ) = 0)
    (zero_perfect : score (perfect ρ) = 0)
    (H : Law → ℝ) (Ha lo hi : ℝ)
    (polar : ∀ Q ∈ admissible ρ, T Q = Q → H Q < lo →
      Nonempty (PolarCase ρ Q r (score Q)))
    (interior : ∀ Q ∈ admissible ρ, T Q = Q → lo ≤ H Q → H Q ≤ hi → score Q < 0)
    (small : ∀ Q ∈ admissible ρ, T Q = Q → hi < H Q →
      Nonempty (SmallCase ρ Q r (score Q) (Ha-H Q))) :
    ∀ Q ∈ admissible ρ, score Q ≤ 0 ∧
      (score Q = 0 ↔ RevealsNothing Q ∨ RevealsBit Q) := by
  have strict (Q : Law) (hQ : Q ∈ admissible ρ) (hfix : T Q = Q)
      (hs : Q ≠ silent ρ) (hp : Q ≠ perfect ρ) : score Q < 0 := by
    rcases lt_or_ge (H Q) lo with h|h
    · obtain ⟨P⟩ := polar Q hQ hfix h
      exact P.strict E.hr hQ hp
    rcases le_or_gt (H Q) hi with h'|h'
    · exact interior Q hQ hfix h h'
    obtain ⟨S⟩ := small Q hQ hfix h'
    have ht := E.below
    have hu := E.integrable
    rw [← hQ.1] at ht hu
    exact S.strict E.hr hQ (ae_of_ae_map measurable_fst.aemeasurable ht)
      (hu.comp_measurable measurable_fst) hs
  have atMax : ∀ Q ∈ admissible ρ, T Q = Q →
      score Q ≤ 0 ∧ (score Q = 0 → Q = silent ρ ∨ Q = perfect ρ) := by
    intro Q hQ ht
    by_cases h : Q = silent ρ
    · exact ⟨by rw [h,zero_silent],fun _ => Or.inl h⟩
    by_cases g : Q = perfect ρ
    · exact ⟨by rw [g,zero_perfect],fun _ => Or.inr g⟩
    have hn := strict Q hQ ht h g
    exact ⟨hn.le, fun eq => (hn.ne eq).elim⟩
  intro Q hQ
  rw [← silent_iff hQ, ← perfect_iff hQ]
  have hz := E.stationary_suffices (fun X => X = silent ρ ∨ X = perfect ρ) atMax Q hQ
  refine ⟨hz.1,hz.2,?_⟩
  rintro (rfl|rfl)
  · exact zero_silent
  · exact zero_perfect

end Stationarity

