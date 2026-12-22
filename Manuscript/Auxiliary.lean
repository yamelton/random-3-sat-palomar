module
public import Manuscript.Statement
import all Manuscript.Statement
public import ThreeSat.Subexponential
import all ThreeSat.Subexponential
public import ThreeSat.Sequences
import all ThreeSat.Sequences
public import ThreeSat.Signed
import all ThreeSat.Signed
@[expose] public section


/-! The auxiliary formula and the subexponential probability bound.
The large-deviation implication requires only a converging sequence of
clause densities. -/

open Filter OAI.FixedClauseThreshold ThreeSat Real
open OAI.FixedClauseThreshold.Computability
open scoped Classical Topology
noncomputable section

namespace Random3SAT

variable {n k : ℕ}

theorem near_iff (F : Raw n k) (δ : ℝ) : NearSat F δ ↔ energy F ≤ δ*n := by
  let I := fun j => (F j).1
  let S := fun j => (F j).2
  change (∃ σ, (relaxedViolations σ I S : ℝ) ≤ δ*n) ↔
    (relaxedMinimumViolations I S : ℝ) ≤ δ*n
  constructor
  · rintro ⟨σ,h⟩
    exact (Nat.cast_le.mpr (relaxedMinimum_le I S σ)).trans h
  intro h
  obtain ⟨σ,hs⟩ := relaxedMinimum_attained I S
  exact ⟨σ,hs.symm ▸ h⟩

theorem raw_card (n k : ℕ) : (Fintype.card (Instance n k) : ℝ) = (2*(n:ℝ))^(3*k) := by
  simp only [Instance,RelaxedClause,Fintype.card_fun,Fintype.card_fin,Fintype.card_prod,
    Fintype.card_bool,Nat.cast_pow,Nat.cast_mul,Nat.cast_ofNat,pow_mul,mul_pow]
  exact mul_comm _ _

theorem near_probability_eq (n k : ℕ) (δ : ℝ) :
    nearProbability n k δ = uniformProbability (fun F : Instance n k => energy F ≤ δ*n) := by
  let e : {F : Raw n k // NearSat F δ} ≃ {F : Instance n k // energy F ≤ δ*n} :=
    (Equiv.refl _).subtypeEquiv (fun F => near_iff F δ)
  unfold nearProbability uniformProbability
  rw [Fintype.card_congr e,raw_card]

variable {m : ℕ → ℕ} {c r : ℝ}

theorem density_close (h : Density m c) {δ : ℝ} (hd : 0 < δ) :
    ∀ᶠ n in atTop, |(m n : ℝ) - c*n| ≤ δ*n := by
  filter_upwards [Metric.tendsto_nhds.mp h δ hd,eventually_ge_atTop (1:ℕ)] with n he hn
  have hn' : 0 < (n:ℝ) := by exact_mod_cast hn
  rw [Real.dist_eq] at he
  rw [← div_le_iff₀ hn',← abs_of_pos hn',← abs_div,abs_of_pos hn',sub_div,
    mul_div_cancel_right₀ _ hn'.ne']
  exact he.le

/-- Above the threshold, the probability of violating at most a small
linear number of clauses is exponentially small. -/
theorem rare_above (h : Threshold r) (hc : Density m c) (hr : r < c) :
    ∃ δ : ℝ, 0 < δ ∧ ∀ᶠ n in atTop, nearProbability n (m n) δ < exp (-(δ*n)) := by
  rw [((threshold_iff _).mp h).unique limit_isThreshold] at hr
  by_contra hn
  apply hr.not_ge
  apply Subexponential.lower
  intro δ hd N
  by_contra! hbad
  apply hn
  refine ⟨δ,hd,?_⟩
  filter_upwards [density_close hc hd,eventually_ge_atTop N,eventually_ge_atTop (1:ℕ)]
    with n he hN hp
  rw [near_probability_eq]
  exact hbad n (m n) (NeZero.of_pos hp) hN he

/-- Markov's inequality for the minimum number of violations. -/
theorem markov (n k : ℕ) [NeZero n] (δ : ℝ) :
    δ*n*(1-nearProbability n k δ) ≤ relaxedFixedMinimum n k := by
  rw [near_probability_eq,← uniformProbability_not,uniformProbability_eq_mean,
    ← uniformMean_const_mul]
  apply uniformMean_mono
  intro F
  split_ifs with h
  · simp
  rw [mul_one]
  exact (lt_of_not_ge h).le

end Random3SAT
