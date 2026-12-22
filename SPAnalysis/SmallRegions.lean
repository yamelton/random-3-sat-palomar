module
public import CertifiedDecision
public import SPAnalysis.SmallContraction
import all SPAnalysis.SmallContraction
public meta import SPAnalysis.SmallContraction
public import SPAnalysis.FiveCover
import all SPAnalysis.FiveCover
public meta import SPAnalysis.FiveCover
public import SPAnalysis.SmallTrialComparison
import all SPAnalysis.SmallTrialComparison
public meta import SPAnalysis.SmallTrialComparison
@[expose] public section


open Set SurveyPropagation.TrialLaw SPA.Global
namespace SurveyPropagation

private def positiveFirst (k i : ℕ) : Bool :=
  match groupBox k i with | none => false | some b => 0<b.lower[0]!.lo

private theorem positive_first_tests :
    (List.range 40).all (positiveFirst 3)=true ∧ (List.range 16).all (positiveFirst 4)=true := by record_decision

noncomputable section
theorem small_mean_positive {k : ℕ} (hk : k=3 ∨ k=4) (i : Fin (panelCount k)) {x : Law}
    (hx : x∈smallCarrier k i (groupCap k:ℝ)) : 0< moment x 1 := by
  have pass : positiveFirst k i=true := by
    rcases hk with rfl|rfl
    · exact List.all_eq_true.mp positive_first_tests.1 i.val (List.mem_range.mpr i.isLt)
    · exact List.all_eq_true.mp positive_first_tests.2 i.val (List.mem_range.mpr i.isLt)
  have eb := groupBox_present hk i
  simp only [positiveFirst,eb,decide_eq_true_eq] at pass
  obtain ⟨inp⟩ := small_moment_input hk i eb hx
  have h := inp.head 0 (by decide)
  have p : (0:ℝ) < (panelBounds k i).lower[0]!.lower := by
    unfold SPA.I.lower
    apply div_pos _ SPA.I.unit_pos
    exact_mod_cast pass
  exact p.trans_le (h.1.1.trans h.2.2.2.1)

def smallClass (k i : ℕ) := smallCarrier k i (groupCap k:ℝ)

theorem domain_of_region {k : ℕ} (hk : k=3 ∨ k=4) (i : Fin (panelCount k)) {t : ℝ} (ht : t∈panelRegion k i) :
    t∈domain k := by rcases hk with rfl|rfl <;> exact ht.1

def smallPanel {k : ℕ} (hk : k=3 ∨ k=4) (i : Fin (panelCount k)) {t : ℝ} (ht : t∈panelRegion k i)
    (N : ℕ) (entry : ordinary k (by omega) t.toNNReal N∈smallClass k i)
    (inv : MapsTo (update k (by omega) t.toNNReal) (smallClass k i) (smallClass k i)) :
    PanelData k (by omega) t where
  carrier := smallClass k i
  compact := compact_smallCarrier _ _ _
  N := N
  entry := entry
  invariant := inv
  q := (panelFactor k)^2
  q_nonneg := sq_nonneg _
  q_lt_one := by rcases hk with rfl|rfl <;> norm_num [panelFactor]
  w := panelWeight k i
  w_pos := panel_weight_pos hk i
  summable := panel_weight_summable hk i
  contraction := fun _ hx _ hy => small_panel_contraction hk i ht hx hy
  finite := fun _ hx => (smallCarrier_cap hx).1
  mean_pos := fun _ hx => small_mean_positive hk i hx

theorem small_region_of_orbits {k : ℕ} (hk : k=3 ∨ k=4) (i : Fin (panelCount k))
    (entry : ∀ t∈panelRegion k i, ∃ N,ordinary k (by omega) t.toNNReal N∈smallClass k i)
    (inv : ∀ t∈panelRegion k i,MapsTo (update k (by omega) t.toNNReal) (smallClass k i) (smallClass k i)) :
    ∃ P : RegionalPanel k (by omega),P.region=panelRegion k i ∧ P.carrier=smallClass k i := by
  refine ⟨⟨panelRegion k i,panelRegion_closed k i,panelRegion_convex k i,smallClass k i,compact_smallCarrier _ _ _,
    (groupCap k:ℝ),fun _ h => smallCarrier_cap h,?_,?_,?_⟩,rfl,rfl⟩
  · intro t ht; obtain ⟨N,en⟩ := entry t ht; exact ⟨smallPanel hk i ht N en (inv t ht),rfl⟩
  · intro t ht x hx hu
    exact score_strict_ascent k (by omega) t.toNNReal (Real.toNNReal_pos.mpr (density_pos k (by omega) t (domain_of_region hk i ht)))
      x (smallCarrier_cap hx).1 hu
  · intro x hx
    exact score_strictConvexOn_density k (by omega) x (smallCarrier_cap hx).1 (small_mean_positive hk i hx)
      (panelRegion k i) (panelRegion_convex k i) (fun t ht => density_pos k (by omega) t (domain_of_region hk i ht))

theorem panel_residual_budget {k : ℕ} (hk : k=3 ∨ k=4) (i : Fin (panelCount k)) {t : ℝ} (ht : t∈panelRegion k i)
    (inv : MapsTo (update k (by omega) t.toNNReal) (smallClass k i) (smallClass k i))
    {z x : Law} (hz : z∈smallClass k i) (fixed : update k (by omega) t.toNNReal z=z) (hx : x∈smallClass k i) :
    score k (by omega) t.toNNReal z-score k (by omega) t.toNNReal x≤
      ((k:ℝ)*((k-1:ℕ):ℝ)/2*(t.toNNReal:ℝ))/(1-panelFactor k)*
        squaredDistance (panelWeight k i) (update k (by omega) t.toNNReal x) x := by
  have ws : (fun j : ℕ => (panelUpper k i j)^(k-2)/((j+1:ℕ):ℝ))=panelWeight k i := by
    funext j; simp only [Nat.cast_add_one,panelWeight]
  have qb : 0≤panelFactor k ∧ panelFactor k<1 := by rcases hk with rfl|rfl <;> norm_num [panelFactor]
  have h := trial_residual_budget_k k (by omega) t.toNNReal (smallClass k i) (panelUpper k i)
    (ws ▸ panel_weight_summable hk i) (fun y hy => ⟨(smallCarrier_cap hy).1,panel_moment_bound hk i hy⟩)
    z hz fixed inv (fun _ hu _ hv => smallCarrier_mixed hu hv) (panelFactor k) qb.1 qb.2
    (by dsimp only; rw [ws]; exact fun _ hu _ hv => small_panel_contraction hk i ht hu hv) x hx
  rw [ws] at h; exact h

end
end SurveyPropagation
