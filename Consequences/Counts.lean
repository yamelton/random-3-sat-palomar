module
public import Manuscript.Sampling
import all Manuscript.Sampling
@[expose] public section


/-! A lower bound on the number of satisfying assignments. The two
probabilities use the same denominators as in the main statement. -/
open Filter OAI.FixedClauseThreshold ThreeSat Real Set
open scoped Classical Topology
noncomputable section

namespace Random3SAT

def solutions {n m : ℕ} (f : Fin m → Clause n) : Finset (Fin n → Bool) :=
  Finset.univ.filter fun σ => ∀ j, ∃ i : ↥(f j).1.val, σ i.val = (f j).2 i

def setSolutions {n m : ℕ} (s : Unordered n m) : Finset (Fin n → Bool) :=
  Finset.univ.filter fun σ => ∀ C ∈ s.val, ∃ i : ↥C.1.val, σ i.val = C.2 i

def manyProbability (n m : ℕ) (u : ℝ) : ℝ :=
  (Fintype.card {f : Fin m → Clause n // exp (u*n) ≤ ((solutions f).card : ℝ)} : ℝ)
    / (8 * (n.choose 3 : ℝ))^m

def manySetProbability (n m : ℕ) (u : ℝ) : ℝ :=
  (Fintype.card {s : Unordered n m // exp (u*n) ≤ ((setSolutions s).card : ℝ)} : ℝ)
    / (8 * n.choose 3).choose m

namespace Count

variable {n m : ℕ} {u : ℝ}

def rich (u : ℝ) (F : Formula n 3 m) : Prop :=
  exp (u*n) ≤ ((restrictSolutions Finset.univ F).card : ℝ)

theorem signed_solutions (f : Fin m → Clause n) :
    solutions f = restrictSolutions Finset.univ (toProper n m f) := by
  ext σ
  rw [mem_restrictSolutions, solutions, Finset.mem_filter]
  exact and_congr_right (fun _ => forall_congr' (fun j => signed_iff (f j) σ))

theorem iid_eq (n m : ℕ) (u : ℝ) : manyProbability n m u =
    uniformProbability (rich (n:=n) (m:=m) u) := by
  have he : {f : Fin m → Clause n // exp (u*n) ≤ ((solutions f).card : ℝ)} ≃
      {F : Formula n 3 m // rich u F} :=
    (toProper n m).subtypeEquiv (fun f => by rw [signed_solutions]; rfl)
  unfold manyProbability uniformProbability
  rw [Fintype.card_congr he,card_formula]
  push_cast
  ring

theorem new_clauses (hn : 3 ≤ n) (d : ℕ) (S : Finset (Assignment n)) :
    survival 3 d S ≤ (S.card:ℝ) * (7/8:ℝ)^d := by
  rw [survival_eq_probability]
  have he : uniformProbability (fun F : Formula n 3 d => ∃ σ ∈ S, Satisfies σ F) =
      uniformProbability (fun F : Formula n 3 d => ∃ σ : S, Satisfies σ.val F) := by
    exact uniformProbability_congr (fun _ => by simp)
  rw [he]
  refine (uniformProbability_exists_le (fun F : Formula n 3 d =>
    fun σ : S => Satisfies σ.val F)).trans_eq ?_
  have one (σ : S) :
      uniformProbability (fun F : Formula n 3 d => Satisfies σ.val F) = (7/8:ℝ)^d := by
    change uniformProbability (fun F : Formula n 3 d => ∀ j, SatisfiesClause σ.val (F j)) = _
    rw [uniformProbability_forall, randomClause_satisfies hn]
    norm_num
  simp only [one,Finset.sum_const,Finset.card_univ,Fintype.card_coe,nsmul_eq_mul]

theorem iterate_eq (n m : ℕ) (f : Finset (Assignment n) → ℝ) (S : Finset (Assignment n)) :
    (clauseAverage 3)^[m] f S =
      uniformMean (fun F : Formula n 3 m => f (restrictSolutions S F)) := by
  induction m generalizing S with
  | zero =>
    simp only [restrictSolutions_zero,uniformMean_const,Function.iterate_zero_apply]
  | succ m ih =>
    rw [Function.iterate_succ_apply',clauseAverage,uniformMean_fin_succ]
    apply uniformMean_congr
    intro C
    rw [ih]
    exact uniformMean_congr (fun F => by rw [restrictSolutions_cons])

theorem many_bound (hn : 3 ≤ n) (m d : ℕ) (u : ℝ) :
    probability n (m+d) ≤ manyProbability n m u + exp (u*n)*(7/8:ℝ)^d := by
  letI : Nonempty (ProperClause n 3) := nonempty_properClause hn
  rw [probability_eq,properSATProbability_eq_survival,← survival_add,iterate_eq,
    iid_eq,uniformProbability_eq_mean]
  rw [← uniformMean_const (α := Formula n 3 m) (exp (u*n)*(7/8:ℝ)^d), ← uniformMean_add]
  apply uniformMean_mono
  intro F
  by_cases h : rich u F
  · rw [if_pos h]
    exact (survival_le_one hn _).trans (le_add_of_nonneg_right (by positivity))
  rw [if_neg h,zero_add]
  exact (new_clauses hn d _).trans (mul_le_mul_of_nonneg_right (le_of_not_ge h)
    (by positivity))

end Count
end Random3SAT
end

