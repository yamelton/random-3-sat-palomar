module
public import Manuscript.Statement
import all Manuscript.Statement
public import ThreeSat.Signed
import all ThreeSat.Signed
public import ThreeSat.SetModel
import all ThreeSat.SetModel
@[expose] public section


/-! A direct counting formula for the unordered model. The same
collision estimate applies to any converging sequence of densities. -/
open Filter OAI.FixedClauseThreshold ThreeSat
open scoped Classical Topology
noncomputable section

namespace Random3SAT

def unorderedEquiv (n m : ℕ) : Unordered n m ≃ ClauseSet n m :=
  (properClauseEquiv n 3).symm.finsetCongr.subtypeEquiv
    (by intro s; rw [Equiv.finsetCongr_apply,Finset.card_map])

theorem set_sat_iff {n m : ℕ} (s : Unordered n m) :
    SetSat s ↔ SetSAT (unorderedEquiv n m s) := by
  let e : Clause n ≃ ProperClause n 3 := (properClauseEquiv n 3).symm
  change SetSat s ↔ ∃ σ : Assignment n,
    ∀ C ∈ s.val.map e.toEmbedding, SatisfiesClause σ C
  constructor
  · rintro ⟨σ,h⟩
    refine ⟨σ, fun C hC => ?_⟩
    obtain ⟨D,hD,rfl⟩ := Finset.mem_map.mp hC
    exact (signed_iff D σ).mp (h _ hD)
  rintro ⟨σ,h⟩
  exact ⟨σ, fun D hD => (signed_iff D σ).mpr (h _ (Finset.mem_map.mpr ⟨D,hD,rfl⟩))⟩

theorem set_probability_eq (n m : ℕ) : setProbability n m = setSATProbability n m := by
  have he : {s : Unordered n m // SetSat s} ≃ {s : ClauseSet n m // SetSAT s} :=
    (unorderedEquiv n m).subtypeEquiv set_sat_iff
  have hk : Fintype.card (ClauseSet n m) = (8*n.choose 3).choose m := by
    unfold ClauseSet
    rw [Fintype.card_finset_len,card_properClause]
    simp [Nat.mul_comm]
  unfold setProbability setSATProbability uniformProbability
  rw [Fintype.card_congr he,hk]

variable {m : ℕ → ℕ} {c r L : ℝ}

/-- The probability of a collision tends to zero at every finite density. -/
theorem collision_limit (h : Density m c) :
    Tendsto (fun n => uniformProbability
      (fun f : Fin (m n) → ProperClause n 3 => Function.Injective f)) atTop (𝓝 1) := by
  have lim : Tendsto (fun n : ℕ => 1 - 4*(c+1)^2/(n:ℝ)) atTop (𝓝 1) := by
    simpa using (tendsto_const_nhds (x := (1:ℝ))).sub
      (tendsto_const_nhds.div_atTop (a:=4*(c+1)^2) tendsto_natCast_atTop_atTop)
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le' lim tendsto_const_nhds ?_
    (Eventually.of_forall fun _ => uniformProbability_le_one _)
  filter_upwards [h.below (lt_add_one c),eventually_ge_atTop (4:ℕ)] with n hm hn
  have hn' : 0 < (n:ℝ) := by exact_mod_cast (show 0 < n by omega)
  have hc : 0 ≤ c+1 := by linarith only [h.nonneg]
  have hm' : (m n : ℝ) ≤ (c+1)*n := (Nat.le_floor_iff (mul_nonneg hc hn'.le)).mp hm
  have hcard := Distinct.proper_card_bound n hn
  have hp : 0 < (Fintype.card (ProperClause n 3):ℝ) := lt_of_lt_of_le (by positivity) hcard
  rw [Distinct.injective_prob]
  refine le_trans ?_ (Distinct.falling_bound _ _ (by exact_mod_cast hp))
  apply sub_le_sub_left
  apply le_trans (div_le_div₀ (sq_nonneg _)
    (pow_le_pow_left₀ (Nat.cast_nonneg _) hm' 2)
    (by positivity : (0:ℝ) < (n:ℝ)^3/4) hcard)
  field_simp
  linarith

theorem transfer_sets (hc : Density m c)
    (h : Tendsto (fun n => properSATProbability n 3 (m n)) atTop (𝓝 L)) :
    Tendsto (fun n => setProbability n (m n)) atTop (𝓝 L) := by
  have hd := collision_limit hc
  have lo := h.sub (tendsto_const_nhds (x := (1:ℝ)) |>.sub hd)
  rw [sub_self,sub_zero] at lo
  have hi : Tendsto (fun n : ℕ => uniformProbability (fun f : Fin (m n) → ProperClause n 3 =>
      Satisfiable f ∧ Function.Injective f)) atTop (𝓝 L) := by
    refine tendsto_of_tendsto_of_tendsto_of_le_of_le' lo h ?_ ?_
    · filter_upwards [eventually_ge_atTop 3] with n hn
      letI : Nonempty (ProperClause n 3) := nonempty_properClause hn
      exact Distinct.inter_lower _ _
    · exact Eventually.of_forall fun n => uniformProbability_mono
        (q := fun f : Fin (m n) → ProperClause n 3 => Satisfiable f) (fun _ a => a.1)
  have ht : Tendsto (fun n => distinctSATProbability n (m n)) atTop (𝓝 L) := by
    simpa only [div_one,distinctSATProbability] using! hi.div hd one_ne_zero
  apply ht.congr'
  filter_upwards [eventually_ge_atTop 3] with n hn
  rw [set_probability_eq,set_eq_distinct hn]

theorem sampling_of_threshold (h : Threshold r) : Sampling r := by
  intro m c hc
  have ht := (threshold_iff _).mp h
  constructor
  · intro hl
    have hu := ht.sequence_below hc hl
    exact ⟨by simpa only [probability_eq] using hu,transfer_sets hc hu⟩
  intro hl
  have hu := ht.sequence_above hc hl
  exact ⟨by simpa only [probability_eq] using hu,transfer_sets hc hu⟩

end Random3SAT
