module
public import SPAnalysis.SixContraction
import all SPAnalysis.SixContraction
public import SPAnalysis.MediumCover
import all SPAnalysis.MediumCover
@[expose] public section


noncomputable section
open MeasureTheory Set Filter
open scoped BigOperators Topology NNReal

namespace SurveyPropagation

private theorem pos_mem {k : ℕ} (hk : 6 ≤ k) {x : Law} (hx : Common.inClass k x) : 0 < moment x 1 := by
  have h : Common.p k < 1 := pow_lt_one₀ (by norm_num : (0:ℝ) ≤ 1/2) (by norm_num) (by omega)
  exact (div_pos (sub_pos.mpr h) (by norm_num)).trans_le hx.1

private def gramPanel {k : ℕ} (hk : 6 ≤ k) {t : ℝ} (ht : t ∈ domain k) : PanelData k (by omega) t where
  carrier := {x | Common.inClass k x}
  compact := Common.compact_inClass k
  N := 0
  entry := Common.initial_mem k
  invariant := fun _ hx => Common.all_invariant (by omega) ht hx
  q := (797/1000)^2
  q_nonneg := by norm_num
  q_lt_one := by norm_num
  w := Common.gramWeight k
  w_pos := Common.gram_weight_pos hk
  summable := Common.gram_weight_summable hk
  contraction := fun _ hx _ hy => Common.six_contraction hk ht hx hy
  finite := fun _ hx => hx.2.2.1
  mean_pos := fun _ hx => pos_mem hk hx

private def gramRegion {k : ℕ} (hk : 6 ≤ k) : RegionalPanel k (by omega) where
  region := domain k
  closed := isClosed_Icc
  convex := convex_Icc _ _
  carrier := {x | Common.inClass k x}
  compact := Common.compact_inClass k
  M := 11/4
  cap := fun _ hx => hx.2.2
  panel := fun _ ht => ⟨gramPanel hk ht,rfl⟩
  ascent := fun t ht x hx hu => score_strict_ascent k (by omega) t.toNNReal
    (Real.toNNReal_pos.mpr (density_pos k (by omega) t ht)) x hx.2.2.1 hu
  fixed_convex := fun x hx => score_strictConvexOn_density k (by omega) x hx.2.2.1 (pos_mem hk hx)
    (domain k) (convex_Icc _ _) (fun t ht => density_pos k (by omega) t ht)

theorem common_panel_ge_six {k : ℕ} (hk : 6≤k) {t : ℝ} (ht : t∈domain k) :
    ∃ p : PanelData k (by omega) t, p.carrier={x | Common.inClass k x} :=
  ⟨gramPanel hk ht,rfl⟩

theorem families_ge_six {k : ℕ} (hk : 6 ≤ k) :
    ∃ (n : ℕ) (P : Fin n → RegionalPanel k (by omega)), (⋃ i, (P i).region)=domain k :=
  ⟨1,fun _ => gramRegion hk,by ext t; simp [gramRegion]⟩

theorem convergence_ge_six (k : ℕ) (hk : 6 ≤ k) : ∃ η : ℝ → Law, isSelection k (by omega) η := by
  classical
  have pick (t : ℝ) (ht : t ∈ domain k) : ∃ x : Law,
      Tendsto (ordinary k (by omega) t.toNNReal) atTop (𝓝 x) ∧ update k (by omega) t.toNNReal x=x ∧
        finiteInverse x ∧ 0 < moment x 1 := by
    let p := gramPanel hk ht
    obtain ⟨x,hx,fix,lim,_⟩ := selected_from_moment_contraction k (by omega) t.toNNReal p.carrier p.compact
      p.N p.entry p.invariant p.q_nonneg p.q_lt_one p.w p.w_pos p.summable p.contraction
    exact ⟨x,lim,fix,p.finite x hx,p.mean_pos x hx⟩
  refine ⟨fun t => if ht : t ∈ domain k then (pick t ht).choose else initial,fun t ht => ?_⟩
  simpa only [dif_pos ht] using (pick t ht).choose_spec

theorem selected_score_strictMono_ge_six {k : ℕ} (hk : 6 ≤ k) (η : ℝ → Law) (sel : isSelection k (by omega) η) :
    StrictMonoOn (selectedScore k (by omega) η) (domain k) := by
  obtain ⟨n,P,cov⟩ := families_ge_six hk
  have der := derivative_on_density_cover k (by omega) P cov η sel
  apply strictMonoOn_of_deriv_pos (convex_Icc _ _) (fun t ht => (der t ht).continuousWithinAt)
  intro t ht; rw [interior_Icc] at ht
  have mem : t ∈ domain k := ⟨ht.1.le,ht.2.le⟩
  rw [((der t mem).hasDerivAt (Icc_mem_nhds ht.1 ht.2)).deriv]
  have ser := clause_series k (by omega) (η t) (sel t mem).2.2.1
  change 0 < ∫ p, logCost p ∂(productLaw k (by omega) (η t) : Measure Message)
  rw [←ser.tsum_eq]
  exact (pow_pos (sel t mem).2.2.2 k).trans_le (mean_pow_le_slope k (η t) ser.summable)

end SurveyPropagation
