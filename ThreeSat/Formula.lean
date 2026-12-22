module
public import ThreeSat.ChangeOfMeasure
import all ThreeSat.ChangeOfMeasure
public import ThreeSat.Warnings
import all ThreeSat.Warnings
public import OAI.Probability.SATComputability.AuxiliaryEnergy
import all OAI.Probability.SATComputability.AuxiliaryEnergy
public import OAI.Probability.SATComputability.SignLaw
import all OAI.Probability.SATComputability.SignLaw
@[expose] public section


/-!
The uniform reference consists of m independent ordered clauses, each with
independent indices (repetitions allowed) and independent signs. This is the
intermediate random formula of §1, before the transfer to proper clauses.
-/

open Finset OAI OAI.DilutedSpinGlass OAI.FixedClauseThreshold
open OAI.FixedClauseThreshold.Computability
open scoped Classical
noncomputable section

namespace ThreeSat

variable {n m : ℕ}

abbrev Instance (n m : ℕ) := Fin m → RelaxedClause n

def energy (F : Instance n m) : ℝ := clauseMinimum F

/-- An optimal assignment for one formula witnesses a cost increase of at most
one on changing any single clause. -/
theorem energy_oneChange : OneChange (@energy n m) := by
  intro i x y h
  unfold energy
  exact_mod_cast clauseMinimum_le_add_one x y i h

theorem uniform_expect {Ω : Type*} [Fintype Ω] [Nonempty Ω] (f : Ω → ℝ) :
    (FiniteLaw.uniform : FiniteLaw Ω).expect f = uniformMean f :=
  FiniteLaw.uniform_expect f

theorem iid_uniform {Ω : Type*} [Fintype Ω] [Nonempty Ω] (m : ℕ) :
    iid (FiniteLaw.uniform : FiniteLaw Ω) m = FiniteLaw.uniform :=
  uniformFiniteLaw_pi.symm

theorem energy_transfer [NeZero n] (P : FiniteLaw (Instance n m))
    {t : ℝ} (ht : 0 ≤ t) (ht' : t ≤ 1) :
    t * (relaxedFixedMinimum n m - P.expect energy) ≤
      KL P FiniteLaw.uniform + m * t^2 := by
  have hd : Dominated P (iid FiniteLaw.uniform m) := by
    rw [iid_uniform]
    exact dominated_uniform P
  have h := entropy_transport FiniteLaw.uniform P hd energy energy_oneChange ht ht'
  rw [iid_uniform, uniform_expect] at h
  exact h

theorem energy_witness (F : Instance n m)
    (w : Fin n → Option Bool) (z : Fin m → Fin 3 → Colour) (good : Fin m → Prop)
    (hc : ∀ c, good c → Warning.ClauseOK z c)
    (hw : ∀ c, good c → ∀ i, Warning.Agrees (w ((F c).1 i)) ((F c).2 i) (z c i))
    (k : ℕ) :
    energy F ≤ (univ.filter fun c => ¬good c).card +
      ((univ.filter (Warning.pairSupport F w good k)).card : ℝ) := by
  obtain ⟨s, _, h⟩ := Warning.count F z good hc hw k
  have hl : clauseMinimum F ≤ (univ.filter fun c => ¬Hit s (F c)).card := by
    apply (relaxedMinimum_le _ _ s).trans
    unfold relaxedViolations
    exact card_le_card fun _ h' => mem_filter.mpr ⟨mem_univ _, (mem_filter.mp h').2⟩
  unfold energy
  exact_mod_cast hl.trans h

/-- Finite pushforward. All hidden choices are summed before taking logarithms. -/
def imageLaw {Ω Γ : Type*} [Fintype Ω] [Fintype Γ] (P : FiniteLaw Ω) (a : Ω → Γ) :
    FiniteLaw Γ where
  weight y := P.expect (fun x => if a x = y then 1 else 0)
  nonneg y := P.expect_nonneg (by intro x; split <;> simp)
  total := by
    rw [← FiniteLaw.expect_fintype_sum]
    simp

theorem image_expect {Ω Γ : Type*} [Fintype Ω] [Fintype Γ] (P : FiniteLaw Ω)
    (a : Ω → Γ) (f : Γ → ℝ) :
    (imageLaw P a).expect f = P.expect (fun x => f (a x)) := by
  simp only [FiniteLaw.expect, imageLaw, Finset.sum_mul, mul_assoc]
  rw [Finset.sum_comm]
  simp

/-- Any finite random construction with a partial assignment and warning labels.
Extra private data, e.g. matchings, may be retained in the sample space. -/
structure WarningLaw (n m : ℕ) where
  sample : Type
  [finite : Fintype sample]
  law : FiniteLaw sample
  formula : sample → Instance n m
  partialValue : sample → Fin n → Option Bool
  labels : sample → Fin m → Fin 3 → Colour
  good : sample → Fin m → Prop
  localClause : ∀ x c, good x c → Warning.ClauseOK (labels x) c
  localVariable : ∀ x c, good x c → ∀ i,
    Warning.Agrees (partialValue x ((formula x c).1 i)) ((formula x c).2 i) (labels x c i)

attribute [instance] WarningLaw.finite

namespace WarningLaw
variable (L : WarningLaw n m)

def publicLaw : FiniteLaw (Instance n m) := imageLaw L.law L.formula

def exceptions : ℝ := L.law.expect (fun x => (univ.filter fun c => ¬L.good x c).card)

def supports (k : ℕ) : ℝ :=
  L.law.expect (fun x => (univ.filter
    (Warning.pairSupport (L.formula x) (L.partialValue x) (L.good x) k)).card)

theorem expected_energy (k : ℕ) :
    L.publicLaw.expect energy ≤ L.exceptions + L.supports k := by
  unfold publicLaw exceptions supports
  rw [image_expect, ← FiniteLaw.expect_add]
  exact L.law.expect_mono fun x =>
    energy_witness _ _ _ _ (L.localClause x) (L.localVariable x) k

theorem transfer [NeZero n] (k : ℕ) {t : ℝ} (ht : 0 ≤ t) (ht' : t ≤ 1) :
    t * (relaxedFixedMinimum n m - (L.exceptions + L.supports k)) ≤
      KL L.publicLaw FiniteLaw.uniform + m * t^2 :=
  (mul_le_mul_of_nonneg_left (sub_le_sub_left (L.expected_energy k) _) ht).trans
    (energy_transfer L.publicLaw ht ht')

end WarningLaw

/-- Existence at arbitrarily large sizes is enough. There is no prescribed speed
of approach to the target density or to zero normalized entropy. -/
def CheapPlanting (r : ℝ) : Prop :=
  ∀ δ : ℝ, 0 < δ → ∀ N : ℕ, ∃ n m : ℕ, ∃ _ : NeZero n,
    N ≤ n ∧ |(m : ℝ) - r*n| ≤ δ*n ∧
    ∃ P : FiniteLaw (Instance n m), KL P FiniteLaw.uniform ≤ δ*n ∧ P.expect energy ≤ δ*n

def WarningCriterion (r : ℝ) : Prop :=
  ∀ δ : ℝ, 0 < δ → ∀ N : ℕ, ∃ n m : ℕ, ∃ _ : NeZero n,
    N ≤ n ∧ |(m : ℝ) - r*n| ≤ δ*n ∧
    ∃ (L : WarningLaw n m) (k : ℕ), KL L.publicLaw FiniteLaw.uniform ≤ δ*n ∧
      L.exceptions + L.supports k ≤ δ*n

theorem WarningCriterion.cheap {r : ℝ} (h : WarningCriterion r) : CheapPlanting r := by
  intro δ hδ N
  obtain ⟨n, m, hn, hN, hr, L, k, hk, hs⟩ := h δ hδ N
  exact ⟨n, m, hn, hN, hr, L.publicLaw, hk, (L.expected_energy k).trans hs⟩

end ThreeSat
