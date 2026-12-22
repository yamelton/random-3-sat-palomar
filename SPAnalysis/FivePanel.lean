module
public import SPAnalysis.FiveMetric
import all SPAnalysis.FiveMetric
public import SPAnalysis.SixCover
import all SPAnalysis.SixCover
@[expose] public section


noncomputable section
open Set Filter
open scoped NNReal Topology
namespace SurveyPropagation
open SPA.Global

private theorem five_mean_pos {x : Law} (hx : Common.inClass 5 x) : 0<moment x 1 :=
  lt_of_lt_of_le (by norm_num [Common.p] : (0:ℝ)<(1-Common.p 5)/2) hx.1

def fivePanel (data : FiveTests) {t : ℝ} (ht : t ∈ domain 5) : PanelData 5 (by decide) t where
  carrier := {x | Common.inClass 5 x}
  compact := Common.compact_inClass 5
  N := 0
  entry := Common.initial_mem 5
  invariant := fun _ hx => Common.all_invariant (by decide) ht hx
  q := (99/100)^2
  q_nonneg := by norm_num
  q_lt_one := by norm_num
  w := fiveMetric (countRate 5 t.toNNReal)
  w_pos := by
    apply five_metric_pos
    have h := Real.toNNReal_pos.mpr (density_pos 5 (by decide) t ht)
    unfold countRate; positivity
  summable := five_metric_summable _
  contraction := fun _ hx _ hy => five_contraction data ht hx hy
  finite := fun _ hx => hx.2.2.1
  mean_pos := fun _ hx => five_mean_pos hx

def fiveRegion (data : FiveTests) : RegionalPanel 5 (by decide) where
  region := domain 5
  closed := isClosed_Icc
  convex := convex_Icc _ _
  carrier := {x | Common.inClass 5 x}
  compact := Common.compact_inClass 5
  M := 11/4
  cap := fun _ hx => hx.2.2
  panel := fun _ ht => ⟨fivePanel data ht,rfl⟩
  ascent := fun t ht x hx hu => score_strict_ascent 5 (by decide) t.toNNReal
    (Real.toNNReal_pos.mpr (density_pos 5 (by decide) t ht)) x hx.2.2.1 hu
  fixed_convex := fun x hx => score_strictConvexOn_density 5 (by decide) x hx.2.2.1 (five_mean_pos hx)
    (domain 5) (convex_Icc _ _) (fun t ht => density_pos 5 (by decide) t ht)

theorem families_from_five_traces (data : FiveTests) {k : ℕ} (hk : 5≤k) :
    ∃ (n : ℕ) (P : Fin n → RegionalPanel k (by omega)), (⋃ i,(P i).region)=domain k := by
  by_cases five : k=5
  · subst k; exact ⟨1,fun _ => fiveRegion data,by ext t; simp [fiveRegion]⟩
  · exact families_ge_six (by omega)

theorem selection_of_cover {k : ℕ} {hk : 2<k}
    (cov : ∃ (n : ℕ) (P : Fin n → RegionalPanel k hk), (⋃ i,(P i).region)=domain k) :
    ∃ η : ℝ → Law,isSelection k hk η := by
  classical
  obtain ⟨n,P,cover⟩ := cov
  have pick (t : ℝ) (ht : t ∈ domain k) : ∃ x : Law,
      Tendsto (ordinary k hk t.toNNReal) atTop (𝓝 x) ∧ update k hk t.toNNReal x=x ∧
      finiteInverse x ∧ 0<moment x 1 := by
    rw [←cover,mem_iUnion] at ht
    obtain ⟨i,hi⟩ := ht
    obtain ⟨p,_⟩ := (P i).panel t hi
    obtain ⟨x,hx,fix,lim,_⟩ := selected_from_moment_contraction k hk t.toNNReal p.carrier p.compact
      p.N p.entry p.invariant p.q_nonneg p.q_lt_one p.w p.w_pos p.summable p.contraction
    exact ⟨x,lim,fix,p.finite x hx,p.mean_pos x hx⟩
  refine ⟨fun t => if ht : t ∈ domain k then (pick t ht).choose else initial,fun t ht => ?_⟩
  simpa only [dif_pos ht] using (pick t ht).choose_spec

end SurveyPropagation
