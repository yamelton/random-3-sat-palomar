module
public import SurveyLink.Sharp
import all SurveyLink.Sharp
@[expose] public section


/-! Obtain both signs from the 64-atom center trial. The trial, its score and its
residual are independent of any selected zero. Repeating the center comparison
and slope bound for an arbitrary selection avoids calling the all-arity sign
theorems when establishing the existence of the selected zero. -/
noncomputable section
open Set Filter SPA.Global SurveyPropagation SurveyPropagation.TrialLaw ThreeSat.Link
open scoped NNReal Classical Topology

namespace TrackKThree.Pivot

theorem families : ∃ (n : ℕ) (P : Fin n → RegionalPanel 3 (by decide)),
    (⋃ i, (P i).region) = domain 3 := by
  have ep := small_orbits 3 (Or.inl rfl)
  have region (i : Fin (panelCount 3)) := small_region_of_orbits (Or.inl rfl) i
    (fun t ht => (ep i t ht).1) (fun t ht => (ep i t ht).2)
  let P (i : Fin (panelCount 3)) := (region i).choose
  exact ⟨_,P,by simpa only [P,(fun i => (region i).choose_spec.1)]
    using panelRegion_cover 3 (by decide)⟩

theorem pivot_bound (η : ℝ → Law) (sel : isSelection 3 (by decide) η) :
    |selectedScore 3 (by decide) η pivot| ≤ 25/10^23 := by
  obtain ⟨⟨N,entry⟩,inv⟩ := small_orbits 3 (Or.inl rfl) idx _ pivot_region
  let p := smallPanel (Or.inl rfl) idx pivot_region N entry inv
  obtain ⟨y,hy,_,lim,unique⟩ := selected_from_moment_contraction 3 (by decide)
    pivot.toNNReal p.carrier p.compact p.N p.entry p.invariant
    p.q_nonneg p.q_lt_one p.w p.w_pos p.summable p.contraction
  have branch := sel _ (domain_of_region (Or.inl rfl) idx pivot_region)
  have he := tendsto_nhds_unique lim branch.1
  have hc : p.carrier = carrier := carrier_eq
  have hp (x : Law) (hx : x ∈ p.carrier) : finiteInverse x ∧ inverseMoment x ≤ 14/3 :=
    smallCarrier_cap (k:=3) (i:=33) (show x ∈ carrier by rw [← hc]; exact hx)
  have hm : η pivot ∈ p.carrier := he ▸ hy
  have hu := selected_maximizes_of_ascent 3 (by decide) _ p.carrier p.compact (η pivot)
    hm p.invariant (he ▸ unique)
    ((score_continuous_on_cap 3 (by decide) _ (14/3)).mono hp)
    (fun x hx => score_strict_ascent 3 (by decide) _ (Real.toNNReal_pos.mpr pivot_positive) x
      (hp x hx).1) ξ pivot_trial
  have hd := panel_residual_budget (Or.inl rfl) idx pivot_region inv hm branch.2.1 pivot_trial
  have h := center_residual weight_bound
  rw [Real.coe_toNNReal _ pivot_positive.le] at hd
  norm_num only [panelFactor,Nat.cast_ofNat,if_true,reduceCtorEq,show 3-1=2 by decide] at hd
  have hs := abs_le.mp center_score
  have hv : pivot = 426678429402444381061/10^20 := rfl
  change squaredDistance weights (update 3 (by decide) pivot.toNNReal ξ) ξ ≤ _ at h
  change _ ≤ score 3 (by decide) pivot.toNNReal ξ ∧
    score 3 (by decide) pivot.toNNReal ξ ≤ _ at hs
  rw [show (3:ℝ)*pivot/(1/50)=
    3*426678429402444381061/10^20/(1-98/100) by rw [hv]; ring] at hd
  unfold weights at h
  rw [selectedScore,abs_le]
  constructor <;> linarith only [hd,hs.1,hs.2,h,hu]

theorem slope_min (η : ℝ → Law) (sel : isSelection 3 (by decide) η)
    {t : ℝ} (ht : t ∈ Icc lowerEndpoint threeSharperDensity) :
    1/13 ≤ clauseSlope 3 (by decide) (η t) := by
  have region : t ∈ panelRegion 3 idx := by
    change _ ∧ t ∈ Icc (21/5+33*(1/500)) (21/5+(33+1)*(1/500))
    exact ⟨interval_inside ht,
      Icc_subset_Icc (by norm_num [lowerEndpoint]) (by norm_num [threeSharperDensity]) ht⟩
  obtain ⟨⟨N,entry⟩,inv⟩ := small_orbits 3 (Or.inl rfl) idx _ region
  let p := smallPanel (Or.inl rfl) idx region N entry inv
  obtain ⟨y,hy,_,lim,_⟩ := selected_from_moment_contraction 3 (by decide)
    t.toNNReal p.carrier p.compact p.N p.entry p.invariant
    p.q_nonneg p.q_lt_one p.w p.w_pos p.summable p.contraction
  have hc : η t ∈ carrier := by rw [← carrier_eq,← tendsto_nhds_unique lim (sel t (interval_inside ht)).1]; exact hy
  have hf := clause_series 3 (by decide) (η t) (smallCarrier_cap hc).1
  refine le_trans ?_ ((mean_pow_le_slope _ _ hf.summable).trans hf.tsum_eq.le)
  exact le_trans (by norm_num) (pow_le_pow_left₀ (by norm_num) (first_two hc).1.1 3)

theorem slope (η : ℝ → Law) (sel : isSelection 3 (by decide) η)
    (x : ℝ) (hx : x ∈ Icc lowerEndpoint threeSharperDensity)
    (y : ℝ) (hy : y ∈ Icc lowerEndpoint threeSharperDensity) (hxy : x ≤ y) :
    (1/13)*(y-x) ≤ selectedScore 3 (by decide) η y - selectedScore 3 (by decide) η x := by
  obtain ⟨n,P,cover⟩ := families
  have hd := derivative_on_density_cover 3 (by decide) P cover η sel
  let g := selectedScore 3 (by decide) η
  have hc : ContinuousOn g (Icc lowerEndpoint threeSharperDensity) :=
    fun t ht => ((hd t (interval_inside ht)).mono interval_inside).continuousWithinAt
  have ha (t : ℝ) (ht : t ∈ interior (Icc lowerEndpoint threeSharperDensity)) :
      HasDerivAt g (clauseSlope 3 (by decide) (η t)) t :=
    (hd t (interval_inside (interior_subset ht))).hasDerivAt
      (Filter.mem_of_superset (mem_interior_iff_mem_nhds.mp ht) interval_inside)
  have hh : DifferentiableOn ℝ g (interior (Icc lowerEndpoint threeSharperDensity)) :=
    fun t ht => (ha t ht).differentiableAt.differentiableWithinAt
  exact (convex_Icc ..).mul_sub_le_image_sub_of_le_deriv hc hh
    (fun t ht => by rw [(ha t ht).deriv]; exact slope_min η sel (interior_subset ht)) x hx y hy hxy

theorem signs (η : ℝ → Law) (sel : isSelection 3 (by decide) η) :
    selectedScore 3 (by decide) η lowerEndpoint < 0 ∧
    0 < selectedScore 3 (by decide) η threeSharperDensity := by
  have mid : pivot ∈ Icc lowerEndpoint threeSharperDensity := by
    norm_num [pivot,ThreeSat.Reference.center,lowerEndpoint,threeSharperDensity,mem_Icc]
  have p := abs_le.mp (pivot_bound η sel)
  have l := slope η sel _ (left_mem_Icc.mpr (mid.1.trans mid.2)) _ mid mid.1
  have r := slope η sel _ mid _ (right_mem_Icc.mpr (mid.1.trans mid.2)) mid.2
  have a : (1:ℝ)/13*(pivot-lowerEndpoint) > 25/10^23 := by
    norm_num [pivot,ThreeSat.Reference.center,lowerEndpoint]
  have b : (1:ℝ)/13*(threeSharperDensity-pivot) > 25/10^23 := by
    norm_num [pivot,ThreeSat.Reference.center,threeSharperDensity]
  constructor
  · have le := p.2.trans_lt (a.trans_le l)
    linarith only [le]
  · have ge := lt_sub_iff_add_lt.mp (b.trans_le r)
    rw [add_comm] at ge
    exact (neg_le_iff_add_nonneg.mp p.1).trans_lt ge

theorem three_sharper_bracket :
    ∃ (η : ℝ → Law) (a : ℝ), isSelection 3 (by decide) η ∧
      a ∈ Ioo (42667842934 / 10^10 : ℝ) (426678429403 / 10^11 : ℝ) ∧
      selectedScore 3 (by decide) η a = 0 ∧
      ∀ t ∈ domain 3, selectedScore 3 (by decide) η t = 0 → t = a := by
  obtain ⟨n,P,cov⟩ := families
  have pick (t : ℝ) (ht : t ∈ domain 3) : ∃ x : Law,
      Tendsto (ordinary 3 (by decide) t.toNNReal) atTop (𝓝 x) ∧
      update 3 (by decide) t.toNNReal x=x ∧ finiteInverse x ∧ 0 < moment x 1 := by
    rw [←cov,mem_iUnion] at ht
    obtain ⟨i,hi⟩ := ht
    obtain ⟨p,_⟩ := (P i).panel t hi
    obtain ⟨x,hx,hfix,lim,_⟩ := selected_from_moment_contraction 3 (by decide) t.toNNReal
      p.carrier p.compact p.N p.entry p.invariant p.q_nonneg p.q_lt_one p.w p.w_pos
      p.summable p.contraction
    exact ⟨x,lim,hfix,p.finite x hx,p.mean_pos x hx⟩
  let η (t : ℝ) := if ht : t ∈ domain 3 then (pick t ht).choose else initial
  have sel : isSelection 3 (by decide) η := fun t ht => by
    simpa only [η,dif_pos ht] using (pick t ht).choose_spec
  have der := derivative_on_density_cover 3 (by decide) P cov η sel
  obtain ⟨left,right⟩ := signs η sel
  obtain ⟨v,hv,zero,unique⟩ := unique_zero_of_inverse_cap 3 (by decide) η
    (a:=leftDensity 3) (b:=rightDensity 3) (l:=lowerEndpoint) (r:=threeSharperDensity)
    (by norm_num [leftDensity,lowerEndpoint]) (by norm_num [lowerEndpoint,threeSharperDensity])
    (by norm_num [rightDensity,threeSharperDensity])
    (fun t ht => (der t ht).continuousWithinAt)
    (fun t ht => (der t ⟨ht.1.le,ht.2.le⟩).hasDerivAt (Icc_mem_nhds ht.1 ht.2))
    (fun t ht => (sel t ⟨ht.1.le,ht.2.le⟩).2.2.1)
    (fun t ht => (sel t ⟨ht.1.le,ht.2.le⟩).2.2.2) left right
  exact ⟨η,v,sel,hv,zero,unique⟩

theorem positive_to_right (η : ℝ → Law) (sel : isSelection 3 (by decide) η)
    {t : ℝ} (ht : rSP < t) (ht' : t ≤ threeSharperDensity) :
    0 < selectedScore 3 (by decide) η t := by
  obtain ⟨n,P,cover⟩ := families
  have hc : ContinuousOn (selectedScore 3 (by decide) η) (domain 3) :=
    fun s hs => (derivative_on_density_cover 3 (by decide) P cover η sel s hs).continuousWithinAt
  have hsub : Icc t threeSharperDensity ⊆ domain 3 :=
    fun _ hu => interval_inside ⟨((bracket_rSP.1.trans ht).le.trans hu.1), hu.2⟩
  by_contra! h
  obtain ⟨s,hs,hz⟩ := intermediate_value_Icc ht' (hc.mono hsub)
    (show (0 : ℝ) ∈ _ from ⟨h, (signs η sel).2.le⟩)
  have he := (selected_iff s).mp ⟨hsub hs, η, sel, hz⟩
  exact ht.not_ge (he ▸ hs.1)

theorem slope_bound (x : ℝ) (hx : x ∈ Icc lowerEndpoint threeSharperDensity)
    (y : ℝ) (hy : y ∈ Icc lowerEndpoint threeSharperDensity) (hxy : x ≤ y) :
    (1/13)*(y-x) ≤ G y-G x :=
  slope family selection x hx y hy hxy

end TrackKThree.Pivot
