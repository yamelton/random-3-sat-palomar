module
public import ThreeSat.Stability.Verified
import all ThreeSat.Stability.Verified
public import ThreeSat.Blind.Regular
import all ThreeSat.Blind.Regular
public import ThreeSat.Thin.Hidden
import all ThreeSat.Thin.Hidden
@[expose] public section


/-! Uniform integrated bounds using the fixed marginal. -/
open MeasureTheory Set Real Finset Filter ThreeSat.Stability ThreeSat.Info
open scoped NNReal Classical Topology
noncomputable section

namespace ThreeSat.Blind

open ThreeSat.Tree ThreeSat.Thin ThreeSat.Extremum


variable {E Ω : Experiment} {P : Process} {t p : ℝ}

def tail (N : ℝ) (u : Triple) := if major u ≤ N then 0 else 120000000*major u

theorem tail_nn {u : Triple} (hu : u ∈ legalBox) (N : ℝ) : 0 ≤ tail N u := by
  unfold tail; split
  · exact le_rfl
  exact mul_nonneg (by norm_num) (major_pos hu).le

theorem major_mean [P.data.Bounds] (he : E.prior = P.data.ν) :
    ∃ c ≤ (14/3)*(13+13:ℝ), Mean P.data.joint (fun z => major (dataTriple z)) c := by
  have ha := Experiment.field_prior he
  have hh : Mean P.data.μ (fun a => a.val⁻¹) (inverse P) := by
    refine Mean.of_int ?_
    rw [← law_pre ha,integrable_map_measure (Measurable.aestronglyMeasurable
      (by fun_prop)) liftPre_m.aemeasurable]
    exact (E.field _).finite
  have hm := hh.nonneg fun a => inv_nonneg.mpr a.2.1.le
  exact ⟨_,mul_le_mul P.data.inv (add_le_add (inverse_le ha) (inverse_le ha))
    (add_nonneg hm hm) (by norm_num),
    (Mean.of_int P.data.finite).prod ((hh.fst P.data.μ).add (hh.snd P.data.μ))⟩

theorem tail_choice [P.data.Bounds] (he : E.prior = P.data.ν) :
    ∃ N > 0, ∃ d ≤ 1/10000, Mean P.data.joint (fun z => tail N (dataTriple z)) d := by
  obtain ⟨c,_,hc⟩ := major_mean he
  let f (n : ℕ) (z : Joint) := tail (n:ℝ) (dataTriple z)
  have hm (n : ℕ) : Measurable (f n) := by
    unfold f tail major dataTriple
    apply Measurable.ite (measurableSet_le (by fun_prop) measurable_const) <;> fun_prop
  have hh (n : ℕ) (z : Joint) : ‖f n z‖ ≤ 120000000*major (dataTriple z) := by
    rw [Real.norm_eq_abs,abs_of_nonneg (tail_nn (data_legal _) _)]
    unfold tail
    split
    · exact mul_nonneg (by norm_num) (major_pos (data_legal z)).le
    exact le_rfl
  have hw : Tendsto (fun n => ∫ z, f n z ∂P.data.joint) atTop (𝓝 0) := by
    rw [← show (∫ _ : Joint, (0:ℝ) ∂P.data.joint) = 0 by simp]
    refine tendsto_integral_of_dominated_convergence _
      (fun n => (hm n).aestronglyMeasurable) (hc.scale 120000000).integrable
      (fun n => ae_of_all _ (hh n)) (ae_of_all _ ?_)
    intro z
    refine tendsto_const_nhds.congr' ?_
    filter_upwards [tendsto_natCast_atTop_atTop.eventually (eventually_ge_atTop (major (dataTriple z)))]
      with n hn
    simp [f,tail,hn]
  obtain ⟨n,hn,hs⟩ := ((hw.eventually (gt_mem_nhds (by norm_num : (0:ℝ) < 1/10000))).and
    (eventually_gt_atTop 0)).exists
  exact ⟨n,by positivity,_,hn.le,Mean.of_int ((hc.scale 120000000).integrable.mono'
    (hm n).aestronglyMeasurable (ae_of_all _ (hh n)))⟩

theorem ref_one (P : Process) [P.data.Bounds] (ht : t ∈ Ico (0:ℝ) 1) :
    ∃ c ≤ q/β, Mean P.data.joint (fun z => pointI t z * back t) c := by
  obtain ⟨hi,hb⟩ := P.data.I_bound ht
  refine ⟨_,?_,(Mean.of_int hi).mul (back t)⟩
  rw [le_div_iff₀ β_pos]
  have hw := mul_le_mul_of_nonneg_right hb (back_pos ht).le
  rw [mul_assoc q,back_cancel ht] at hw
  linarith only [hw]

theorem ref_mean [P.data.Bounds] (he : E.prior = P.data.ν)
    (ht : t ∈ Ico (0:ℝ) 1) (hp : p ∈ Ico (0:ℝ) 1) :
    ∃ c ≤ 774/10000, Mean P.data.joint (refCost t p) c := by
  obtain ⟨a,ha,ha'⟩ := ref_one P ht
  obtain ⟨b,hb,hb'⟩ := ref_one P hp
  obtain ⟨c,hc,hc'⟩ := major_mean he
  refine ⟨_,?_,(((ha'.scale 3).add hb').div 4).add (hc'.scale (4*guardCost))⟩
  norm_num [guardCost,q,β] at ha hb ⊢
  linarith only [ha,hb,hc]

theorem control [P.data.Bounds] (he : E.prior = P.data.ν) :
    ∃ C > 0, ∀ {t p : ℝ}, t ∈ Ico (0:ℝ) 1 → p ∈ Ico (0:ℝ) 1 →
    ∃ g : Joint → ℝ, ∃ c ≤ 776/10000, Mean P.data.joint g c ∧
    ∀ z v, v ∈ box → normalized t p (dataTriple z) v ≤
      g z + C * error (dataTriple z) v := by
  obtain ⟨N,hN,d,hd,hd'⟩ := tail_choice he
  obtain ⟨δ,hδ,hw⟩ := response_uniform hN (by norm_num : (0:ℝ) < 1/10000)
  let C := 120000000 * N / δ
  have hC : 0 < C := by unfold C; positivity
  refine ⟨C,hC,?_⟩
  intro t p ht hp
  obtain ⟨a,ha,ha'⟩ := ref_mean he ht hp
  refine ⟨_,_,?_,(ha'.add hd').add (Mean.const _ (1/10000)),?_⟩
  · linarith only [hd,ha]
  intro z v hv
  have hu := data_legal z
  have hr := diag_comparison ht hp z
  have hf := (response_nonneg hu ht hp (box_mem hu)).trans hr
  have hg := mul_nonneg hC.le (error_nn (dataTriple z) v)
  have hh := (normalized_bound hu hv ht hp).2
  have hm := tail_nn hu N
  by_cases hn : major (dataTriple z) ≤ N
  · rcases lt_or_ge (error (dataTriple z) v) δ with he'|he'
    · have hq := hw (Ico_subset_Icc_self ht) (Ico_subset_Icc_self hp) hu hn he'
      linarith only [normalized_le hu ht hp hv,hq,hr,hg,hm]
    have hy := mul_le_mul_of_nonneg_left he' hC.le
    rw [show C * δ = 120000000*N from div_mul_cancel₀ _ hδ.ne'] at hy
    linarith only [hh,hn,hy,hf,hm]
  simp only [tail,if_neg hn]
  linarith only [hf,hg,hh]

end ThreeSat.Blind
