module
public import Consequences.Counts
import all Consequences.Counts
@[expose] public section


/-! Permuting the clauses preserves the entire set of solutions. -/
open Filter OAI.FixedClauseThreshold ThreeSat Real Set
open scoped Classical Topology
noncomputable section

namespace Random3SAT.Count
open ThreeSat.Ordering

variable {n m : ℕ} {u : ℝ}

def fullSolutions (s : ClauseSet n m) : Finset (Assignment n) :=
  Finset.univ.filter fun σ => ∀ C ∈ s.val, SatisfiesClause σ C

def plenty (u : ℝ) (s : ClauseSet n m) : Prop :=
  exp (u*n) ≤ ((fullSolutions s).card:ℝ)

theorem signed_set (s : Unordered n m) :
    setSolutions s = fullSolutions (unorderedEquiv n m s) := by
  let e : Clause n ≃ ProperClause n 3 := (properClauseEquiv n 3).symm
  ext σ
  rw [setSolutions,fullSolutions,Finset.mem_filter,Finset.mem_filter]
  refine and_congr_right (fun _ => ?_)
  change _ ↔ ∀ C ∈ s.val.map e.toEmbedding, SatisfiesClause σ C
  constructor
  · intro h C hC
    obtain ⟨D,hD,rfl⟩ := Finset.mem_map.mp hC
    exact (signed_iff D σ).mp (h _ hD)
  exact fun h C hC => (signed_iff C σ).mpr (h _ (Finset.mem_map.mpr ⟨C,hC,rfl⟩))

theorem forget_eq (f : Sample n m) :
    fullSolutions (forget f) = restrictSolutions Finset.univ f.val := by
  ext σ
  rw [fullSolutions,Finset.mem_filter,mem_restrictSolutions]
  refine and_congr_right (fun _ => ?_)
  constructor
  · intro h j
    exact h _ ((Ordering.mem f _).mpr ⟨j,rfl⟩)
  intro h C hC
  obtain ⟨j,rfl⟩ := (Ordering.mem f _).mp hC
  exact h j

theorem set_eq (n m : ℕ) (u : ℝ) :
    manySetProbability n m u =
      uniformProbability (fun f : Sample n m => rich u f.val) := by
  have he : {s : Unordered n m // exp (u*n) ≤ ((setSolutions s).card : ℝ)} ≃
      {s : ClauseSet n m // plenty u s} :=
    (unorderedEquiv n m).subtypeEquiv (fun f => by rw [signed_set]; rfl)
  have hk : Fintype.card (ClauseSet n m) = (8*n.choose 3).choose m := by
    unfold ClauseSet
    rw [Fintype.card_finset_len,card_properClause]
    simp [Nat.mul_comm]
  unfold manySetProbability
  rw [Fintype.card_congr he,← hk]
  change uniformProbability (plenty (n:=n) (m:=m) u) = _
  rw [uniformProbability_eq_mean,uniformProbability_eq_mean,← uniformMean_equiv (Ordering.equiv n m),
    uniformMean_prod]
  apply uniformMean_congr
  intro s
  rw [← uniformMean_const (α := Orders m) (if plenty u s then (1:ℝ) else 0)]
  apply uniformMean_congr
  intro e
  have h : fullSolutions s = restrictSolutions Finset.univ (Ordering.equiv n m (s,e)).val := by
    simpa only [forget_enum] using! forget_eq (enum (s,e))
  simp only [plenty, rich, h]
  split <;> first | exact (if_pos (by assumption)).symm | exact (if_neg (by assumption)).symm | rfl

theorem conditional_eq (hn : 3 ≤ n) (m : ℕ) (u : ℝ) :
    manySetProbability n m u =
      uniformProbability (fun F : Formula n 3 m => rich u F ∧ Function.Injective F) /
        uniformProbability (fun F : Formula n 3 m => Function.Injective F) := by
  letI : Nonempty (ProperClause n 3) := nonempty_properClause hn
  rw [set_eq,Ordering.conditional]
  exact Ordering.prob_ext _

theorem without_replacement {m : ℕ → ℕ} {c : ℝ}
    (hc : Density m c) (hu : Tendsto (fun n => manyProbability n (m n) u) atTop (𝓝 1)) :
    Tendsto (fun n => manySetProbability n (m n) u) atTop (𝓝 1) := by
  have hd := collision_limit hc
  have h := hu.sub ((tendsto_const_nhds (x:=(1:ℝ))).sub hd)
  rw [sub_self,sub_zero] at h
  have hg : Tendsto (fun n => uniformProbability
      (fun F : Formula n 3 (m n) => rich u F ∧ Function.Injective F)) atTop (𝓝 1) := by
    refine tendsto_of_tendsto_of_tendsto_of_le_of_le' h hd ?_ ?_
    · filter_upwards [eventually_ge_atTop (3:ℕ)] with n hn
      letI : Nonempty (ProperClause n 3) := nonempty_properClause hn
      rw [iid_eq]
      exact Distinct.inter_lower _ _
    exact Eventually.of_forall fun _ => uniformProbability_mono
      (q:=fun f => Function.Injective f) (fun _ a => a.2)
  have ht := hg.div hd one_ne_zero
  rw [div_one] at ht
  apply ht.congr'
  exact (eventually_ge_atTop (3:ℕ)).mono fun _ hn => (conditional_eq hn _ _).symm

end Random3SAT.Count
end
