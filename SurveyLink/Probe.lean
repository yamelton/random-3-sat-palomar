module
public import CertifiedDecision
public import SurveyLink.Reference
import all SurveyLink.Reference
public meta import SurveyLink.Reference
@[expose] public section


/-! The reference density lies in the same contracting panel as the
selected root. Comparison of scores at that single density. -/
open SurveyPropagation SurveyPropagation.TrialLaw MeasureTheory Set Real
open ThreeSat.Reference ThreeSat.Quadrature ThreeSat.Propagation
open scoped NNReal Classical Topology
noncomputable section

namespace ThreeSat.Link


open SPA.Global Filter

abbrev idx := SPA.ThreeLeft.threePanel
abbrev weights := panelWeight 3 33
abbrev pivot := Reference.center
def G := selectedScore 3 (by decide) family

attribute [local irreducible] panelBounds

private def heads :=
  (List.range headSize).all fun j => decide
    (qHi (panelBounds 3 33).upper[j]! * ((j:ℚ)+1) ≤ 2)

private theorem checked_heads : heads := by record_decision

theorem upper_cap (j : ℕ) : panelUpper 3 33 j * ((j:ℝ)+1) ≤ 2 := by
  by_cases hj : j < headSize
  · have hh := of_decide_eq_true (List.all_eq_true.mp checked_heads j (List.mem_range.mpr hj))
    rw [panelUpper,inputUpper,if_pos hj,← cast_qHi]
    exact_mod_cast hh
  rw [SPA.ThreeLeft.cap_real _ (le_of_not_gt hj),div_mul_cancel₀ _ (by positivity)]
  norm_num

theorem weight_bound : Weight weights := by
  intro j
  refine ⟨(panel_weight_pos (Or.inl rfl) idx j).le,?_⟩
  rw [weights,panelWeight,show 3-2=1 by decide,pow_one,pow_two,← div_div]
  exact div_le_div_of_nonneg_right ((le_div_iff₀ (by positivity)).mpr (upper_cap j)) (by positivity)

theorem carrier_eq : smallClass 3 idx = carrier := by
  norm_num [smallClass,carrier,idx,SPA.ThreeLeft.threePanel,groupCap]

theorem pivot_region : pivot ∈ panelRegion 3 idx := by
  change _ ∧ pivot ∈ Icc (21/5+33*(1/500)) (21/5+(33+1)*(1/500))
  norm_num [pivot,Reference.center,domain,leftDensity,rightDensity,mem_Icc]

theorem pivot_positive : 0 < pivot := by norm_num [pivot,Reference.center]

theorem pivot_selected : family pivot ∈ smallClass 3 idx := by
  rw [carrier_eq]
  exact (panel_mem (s:=pivot) (by norm_num [pivot,Reference.center])
    (by norm_num [pivot,Reference.center])).1

theorem pivot_trial : ξ ∈ smallClass 3 idx := by rw [carrier_eq]; exact trial_mem

theorem selected_dominates : score 3 (by decide) pivot.toNNReal ξ ≤ G pivot := by
  obtain ⟨⟨N, entry⟩, inv⟩ := small_orbits 3 (Or.inl rfl) idx _ pivot_region
  let p := smallPanel (Or.inl rfl) idx pivot_region N entry inv
  obtain ⟨y,hy,_,lim,unique⟩ := selected_from_moment_contraction 3 (by decide)
    pivot.toNNReal p.carrier p.compact p.N p.entry p.invariant
    p.q_nonneg p.q_lt_one p.w p.w_pos p.summable p.contraction
  have he := tendsto_nhds_unique lim (selection _ (domain_of_region (Or.inl rfl) idx pivot_region)).1
  have hc : p.carrier = carrier := carrier_eq
  have hp (x : Law) (hx : x ∈ p.carrier) : finiteInverse x ∧ inverseMoment x ≤ 14/3 :=
    smallCarrier_cap (k:=3) (i:=33) (show x ∈ carrier by rw [← hc]; exact hx)
  exact selected_maximizes_of_ascent 3 (by decide) _ p.carrier p.compact (family pivot)
    (he ▸ hy) p.invariant (he ▸ unique)
    ((score_continuous_on_cap 3 (by decide) _ (14/3)).mono hp)
    (fun x hx => score_strict_ascent 3 (by decide) _ (Real.toNNReal_pos.mpr pivot_positive) x
      (hp x hx).1) ξ pivot_trial

theorem pivot_score : |G pivot| ≤ 25/10^23 := by
  have hi := (small_orbits 3 (Or.inl rfl) idx _ pivot_region).2
  have hd := panel_residual_budget (Or.inl rfl) idx pivot_region hi pivot_selected
    (selection _ (domain_of_region (Or.inl rfl) idx pivot_region)).2.1 pivot_trial
  have h := center_residual weight_bound
  have hp := pivot_positive
  rw [Real.coe_toNNReal _ hp.le] at hd
  norm_num only [panelFactor,Nat.cast_ofNat,if_true,reduceCtorEq,show 3-1=2 by decide] at hd
  have hs := abs_le.mp center_score
  have hu := selected_dominates
  change score 3 (by decide) pivot.toNNReal (family pivot) -
    score 3 (by decide) pivot.toNNReal ξ ≤ _ at hd
  unfold G selectedScore at hu ⊢
  rw [abs_le]
  have hv : pivot = 426678429402444381061/10^20 := rfl
  change squaredDistance weights (update 3 (by decide) pivot.toNNReal ξ) ξ ≤ _ at h
  change _ ≤ score 3 (by decide) pivot.toNNReal ξ ∧
    score 3 (by decide) pivot.toNNReal ξ ≤ _ at hs
  rw [show (3:ℝ)*pivot/(1/50)=
    3*426678429402444381061/10^20/(1-98/100) by rw [hv]; ring] at hd
  unfold weights at h
  constructor <;> linarith only [hd,hs.1,hs.2,h,hu]

end ThreeSat.Link
