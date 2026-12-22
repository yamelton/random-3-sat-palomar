module
public import SPAnalysis.Statement
import all SPAnalysis.Statement
public import SPAnalysis.VariationalPanel
import all SPAnalysis.VariationalPanel
@[expose] public section


noncomputable section
open MeasureTheory Set Filter
open scoped Topology BigOperators

namespace SurveyPropagation

theorem density_pos (k : ℕ) (hk : 2 < k) (t : ℝ) (ht : t ∈ domain k) : 0 < t := by
  apply lt_of_lt_of_le _ ht.1
  by_cases h3 : k=3
  · norm_num [leftDensity,h3]
  · rw [leftDensity,if_neg h3]
    have hp := pow_le_pow_right₀ (by norm_num : (1:ℝ) ≤ 2) (show 4 ≤ k by omega)
    norm_num at hp
    have h := mul_le_mul_of_nonneg_right hp (Real.log_nonneg (by norm_num : (1:ℝ) ≤ 2))
    linarith only [h,Real.log_two_gt_d9]

/-- Each region is one closed density interval with a common class of laws.
The record lists the inputs still required from the uniform estimates and
the variational inequality. -/
structure RegionalPanel (k : ℕ) (hk : 2 < k) where
  region : Set ℝ
  closed : IsClosed region
  convex : Convex ℝ region
  carrier : Set Law
  compact : IsCompact carrier
  M : ℝ
  cap : ∀ x ∈ carrier, finiteInverse x ∧ inverseMoment x ≤ M
  panel : ∀ t ∈ region, ∃ p : PanelData k hk t, p.carrier=carrier
  ascent : ∀ t ∈ region, ∀ x ∈ carrier, update k hk t.toNNReal x ≠ x →
    score k hk t.toNNReal x < score k hk t.toNNReal (update k hk t.toNNReal x)
  fixed_convex : ∀ x ∈ carrier, StrictConvexOn ℝ region (fun v : ℝ => score k hk v.toNNReal x)

private theorem glue_derivatives {n : ℕ} (S : Fin n → Set ℝ) (closed : ∀ i, IsClosed (S i))
    (g m : ℝ → ℝ) (localDer : ∀ i, ∀ t ∈ S i, HasDerivWithinAt g (m t) (S i) t) (t : ℝ) :
    HasDerivWithinAt g (m t) (⋃ i, S i) t := by
  classical
  have emptyDer (A : Set ℝ) (hA : t ∉ closure A) : HasDerivWithinAt g (m t) A t := by
    rw [hasDerivWithinAt_iff_tendsto_slope,notMem_closure_iff_nhdsWithin_eq_bot.mp
      (show t ∉ closure (A \ {t}) from fun ht => hA (closure_mono diff_subset ht))]
    exact tendsto_bot
  have each (i : Fin n) : HasDerivWithinAt g (m t) (S i) t := by
    by_cases ht : t ∈ S i
    · exact localDer i t ht
    · exact emptyDer _ (by simpa only [(closed i).closure_eq] using ht)
  have finite (s : Finset (Fin n)) : HasDerivWithinAt g (m t) (⋃ i ∈ s, S i) t := by
    induction s using Finset.induction_on with
    | empty => simpa using emptyDer ∅ (by simp)
    | insert i s _ ih => rw [Finset.set_biUnion_insert]; exact (each i).union ih
  simpa using finite Finset.univ

/-- Every panel derivative, including at a join, agrees with the same
clause expectation because both branch limits come from the same orbit. -/
theorem derivative_on_density_cover (k : ℕ) (hk : 2 < k) {n : ℕ} (P : Fin n → RegionalPanel k hk)
    (cover : (⋃ i, (P i).region) = domain k) (η : ℝ → Law) (sel : isSelection k hk η) :
    ∀ t ∈ domain k, HasDerivWithinAt (selectedScore k hk η) (clauseSlope k (by omega) (η t)) (domain k) t := by
  have subset (i : Fin n) : (P i).region ⊆ domain k := cover ▸ subset_iUnion (fun j => (P j).region) i
  have localDer (i : Fin n) (t : ℝ) (ht : t ∈ (P i).region) : HasDerivWithinAt (selectedScore k hk η) (clauseSlope k (by omega) (η t)) (P i).region t := by
    let B := P i
    have properties (v : ℝ) (hv : v ∈ B.region) : η v ∈ B.carrier ∧ MapsTo (update k hk v.toNNReal) B.carrier B.carrier ∧
        ∀ y ∈ B.carrier, update k hk v.toNNReal y=y → y=η v := by
      obtain ⟨p,hp⟩ := B.panel v hv
      rw [← hp]
      obtain ⟨y,hy,_,lim,uniq⟩ := selected_from_moment_contraction k hk v.toNNReal p.carrier p.compact p.N p.entry p.invariant
        p.q_nonneg p.q_lt_one p.w p.w_pos p.summable p.contraction
      have e := tendsto_nhds_unique lim (sel v (subset i hv)).1
      exact ⟨e ▸ hy,p.invariant,e ▸ uniq⟩
    exact (selected_variational_panel k hk B.region B.convex (fun v hv => density_pos k hk v (subset i hv)) B.carrier B.compact B.M B.cap η
      (fun v hv => (properties v hv).1) (fun v hv => (properties v hv).2.1) (fun v hv => (sel v (subset i hv)).2.1)
      (fun v hv => (properties v hv).2.2) B.ascent B.fixed_convex).2 t ht
  intro t _
  rw [← cover]
  exact glue_derivatives _ (fun i => (P i).closed) _ _ localDer t

/-- The global implication with no selected-score regularity assumed.
Its outstanding inputs concern the real panels, strict ascent, convexity
of fixed-input scores, and the two signs of the selected score. -/
theorem convergence_and_zero_of_variational_cover
    (families : ∀ k (hk : 2 < k), ∃ (n : ℕ) (P : Fin n → RegionalPanel k hk), (⋃ i, (P i).region) = domain k)
    (signs : ∀ k (hk : 2 < k) (η : ℝ → Law), isSelection k hk η →
      selectedScore k hk η (bracket k).1 < 0 ∧ 0 < selectedScore k hk η (bracket k).2) :
    WeakConvergenceAndUniqueZero := by
  apply convergence_and_zero_of_panels_and_score
  · intro k hk t ht
    obtain ⟨n,P,cover⟩ := families k hk
    rw [← cover,mem_iUnion] at ht
    obtain ⟨i,hi⟩ := ht
    obtain ⟨p,_⟩ := (P i).panel t hi
    exact ⟨p⟩
  · intro k hk η sel
    obtain ⟨n,P,cover⟩ := families k hk
    have der := derivative_on_density_cover k hk P cover η sel
    exact ⟨fun t ht => (der t ht).continuousWithinAt,fun t ht =>
      (der t ⟨ht.1.le,ht.2.le⟩).hasDerivAt (Icc_mem_nhds ht.1 ht.2),signs k hk η sel⟩

end SurveyPropagation
