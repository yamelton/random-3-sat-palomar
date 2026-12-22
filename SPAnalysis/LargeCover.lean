module
public import SPAnalysis.LargeContraction
import all SPAnalysis.LargeContraction
public import SPAnalysis.LargeSigns
import all SPAnalysis.LargeSigns
public import SPAnalysis.CompactCarriers
import all SPAnalysis.CompactCarriers
@[expose] public section


noncomputable section
open MeasureTheory Set Filter
open scoped NNReal Topology BigOperators

namespace SurveyPropagation

private theorem common_positive {k : ℕ} (hk : 2 < k) {x : Law} (hx : Common.inClass k x) :
    0 < moment x 1 := by
  have hp : Common.p k < 1 := pow_lt_one₀ (by norm_num : 0 ≤ (1/2:ℝ)) (by norm_num) (by omega)
  exact (by linarith only [hp] : 0 < (1-Common.p k)/2).trans_le hx.1

private def largePanel {k : ℕ} (hk : 16 ≤ k) {t : ℝ} (ht : t ∈ domain k) : PanelData k (by omega) t where
  carrier := {x | Common.inClass k x}
  compact := Common.compact_inClass k
  N := 0
  entry := Common.initial_mem k
  invariant := fun _ hx => Common.large_invariant (by omega) ht hx
  q := 9/16
  q_nonneg := by norm_num
  q_lt_one := by norm_num
  w := Response.weight
  w_pos := Response.weight_pos
  summable := Response.weight_summable
  contraction := fun _ hx _ hy => Response.large_contraction hk ht hx hy
  finite := fun _ hx => hx.2.2.1
  mean_pos := fun _ hx => common_positive (by omega) hx

private def largeRegion {k : ℕ} (hk : 16 ≤ k) : RegionalPanel k (by omega) where
  region := domain k
  closed := isClosed_Icc
  convex := convex_Icc _ _
  carrier := {x | Common.inClass k x}
  compact := Common.compact_inClass k
  M := 11/4
  cap := fun _ hx => hx.2.2
  panel := fun _ ht => ⟨largePanel hk ht,rfl⟩
  ascent := fun t ht x hx hu => score_strict_ascent k (by omega) t.toNNReal
    (Real.toNNReal_pos.mpr (density_pos k (by omega) t ht)) x hx.2.2.1 hu
  fixed_convex := fun x hx => score_strictConvexOn_density k (by omega) x hx.2.2.1
    (common_positive (by omega) hx) (domain k) (convex_Icc _ _) (fun t ht => density_pos k (by omega) t ht)

/-- The cover hypothesis of the all-k theorem, instantiated on the large-k range. -/
theorem families_ge_sixteen {k : ℕ} (hk : 16 ≤ k) :
    ∃ (n : ℕ) (P : Fin n → RegionalPanel k (by omega)), (⋃ i, (P i).region)=domain k :=
  ⟨1,fun _ => largeRegion hk,by
    ext t; constructor
    · intro ht; obtain ⟨i,hi⟩ := mem_iUnion.mp ht; exact hi
    · intro ht; exact mem_iUnion.mpr ⟨(0 : Fin 1),ht⟩⟩

/-- Pointwise assembly uses exactly the two inputs of the global implication. -/
theorem convergence_and_zero_at (k : ℕ) (hk : 2 < k)
    (cover : ∃ (n : ℕ) (P : Fin n → RegionalPanel k hk), (⋃ i, (P i).region) = domain k)
    (signs : ∀ η : ℝ → Law, isSelection k hk η → selectedScore k hk η (bracket k).1 < 0 ∧
      0 < selectedScore k hk η (bracket k).2) :
    ∃ (η : ℝ → Law) (a : ℝ), isSelection k hk η ∧ a ∈ Ioo (bracket k).1 (bracket k).2 ∧
      selectedScore k hk η a=0 ∧ ∀ t ∈ domain k, selectedScore k hk η t=0 → t=a := by
  classical
  obtain ⟨n,P,cov⟩ := cover
  have pick (t : ℝ) (ht : t ∈ domain k) : ∃ x : Law,
      Tendsto (ordinary k hk t.toNNReal) atTop (𝓝 x) ∧ update k hk t.toNNReal x=x ∧
      finiteInverse x ∧ 0 < moment x 1 := by
    rw [←cov,mem_iUnion] at ht
    obtain ⟨i,hi⟩ := ht
    obtain ⟨p,_⟩ := (P i).panel t hi
    obtain ⟨x,hx,hfix,lim,_⟩ := selected_from_moment_contraction k hk t.toNNReal p.carrier p.compact
      p.N p.entry p.invariant p.q_nonneg p.q_lt_one p.w p.w_pos p.summable p.contraction
    exact ⟨x,lim,hfix,p.finite x hx,p.mean_pos x hx⟩
  let η (t : ℝ) := if ht : t ∈ domain k then (pick t ht).choose else initial
  have sel : isSelection k hk η := fun t ht => by simpa only [η,dif_pos ht] using (pick t ht).choose_spec
  have der := derivative_on_density_cover k hk P cov η sel
  obtain ⟨a,b,c⟩ := bracket_in_domain k hk
  obtain ⟨left,right⟩ := signs η sel
  obtain ⟨v,hv,zero,unique⟩ := unique_zero_of_inverse_cap k hk η a.le b.le c.le
    (fun t ht => (der t ht).continuousWithinAt) (fun t ht =>
      (der t ⟨ht.1.le,ht.2.le⟩).hasDerivAt (Icc_mem_nhds ht.1 ht.2))
    (fun t ht => (sel t ⟨ht.1.le,ht.2.le⟩).2.2.1) (fun t ht => (sel t ⟨ht.1.le,ht.2.le⟩).2.2.2) left right
  exact ⟨η,v,sel,hv,zero,unique⟩

/-- Unconditional convergence from δ₁/₂ on the full prescribed interval and
existence and uniqueness of the selected score zero. -/
theorem convergence_and_zero_ge_sixteen (k : ℕ) (hk : 16 ≤ k) :
    ∃ (η : ℝ → Law) (a : ℝ), isSelection k (by omega) η ∧ a ∈ Ioo (bracket k).1 (bracket k).2 ∧
      selectedScore k (by omega) η a=0 ∧ ∀ t ∈ domain k, selectedScore k (by omega) η t=0 → t=a :=
  convergence_and_zero_at k (by omega) (families_ge_sixteen hk) (Common.large_signs (by omega))

end SurveyPropagation
