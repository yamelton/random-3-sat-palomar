module
public import SPAnalysis.RetainedTrialScore
import all SPAnalysis.RetainedTrialScore
public import SPAnalysis.SiteRightError
import all SPAnalysis.SiteRightError
public import SPAnalysis.FiveCover
import all SPAnalysis.FiveCover
public import EndpointAudit.PositiveTrialChecks
import all EndpointAudit.PositiveTrialChecks
@[expose] public section


noncomputable section
open MeasureTheory Set Filter SurveyPropagation SurveyPropagation.Fourier
open scoped NNReal Topology
namespace SPA.SiteQuadrature
set_option maxRecDepth 8000
attribute [local irreducible] retained

private theorem tolerance_contains : (rat 1 (10^18)).Contains (1/10^18:ℝ) := by
  have h := I.contains_rat 1 (1000000000000000000:ℤ) (by decide)
  convert h using 2 <;> norm_num

theorem positive_of_certificate (r : Trial) (hr : r∈trials) (hk : 2<r.k) (α : ℝ≥0) {t : I}
    (ht : t.Contains (α:ℝ)) (cert : certifiesPositive r t=true) :
    0<score r.k hk α (printedLaw r hr) := by
  let w := printedWarnings r hr (by omega)
  let ρ := countRate r.k α
  let rate := overNat (scale t r.k) 2
  let xs := trialProducts r (r.k-1)
  unfold certifiesPositive at cert
  obtain ⟨tests,field⟩ := Bool.and_eq_true_iff.mp cert
  obtain ⟨rows,cut⟩ := Bool.and_eq_true_iff.mp tests
  have rt : rate.Contains (ρ:ℝ) := by
    simpa [ρ,countRate,rate,mul_comm] using I.contains_overNat (I.contains_scale ht r.k) (by decide : 0<2)
  change (ok (fieldCap xs rate) && ok (rat 8 5) && decide ((fieldCap xs rate).hi≤(rat 8 5).lo))=true at field
  have valid := (Bool.and_eq_true_iff.mp (Bool.and_eq_true_iff.mp field).1).1
  have cap := contains_trial_field_cap r (TrialLaw.valid_printed r hr) (r.k-1) (by omega) rt valid
  have rhs : (rat 8 5).Contains (8/5:ℝ) := by simpa using I.contains_rat 8 5 (by decide)
  have left : (fieldCap xs rate).hi ≤ (rat 8 5).lo := of_decide_eq_true (Bool.and_eq_true_iff.mp field).2
  have limit : (ρ:ℝ)*(∫ p,(p:ℝ)^2/(1-(p:ℝ)) ∂(w:Measure Message))≤8/5 :=
    cap.2.trans ((div_le_div_of_nonneg_right (by exact_mod_cast left) I.unit_pos.le).trans rhs.1)
  have hw := finiteInverse_productLaw (r.k-1) (by omega) (printedLaw r hr) (TrialLaw.finite r (TrialLaw.valid_printed r hr))
  have floor := finite_site_lower_32 r.k hk α (printedLaw r hr) hw limit
  have q := retained_contains r hr hk α ht 32 rows
  have hi := I.real_lt_of_below tolerance_contains q cut
  change 1/10^18 < finiteSite ρ w 32 1024 16-_ at hi
  change finiteSite ρ w 32 1024 16-1/10^18≤_ at floor
  change 0 < (∫ a,siteCost a.1 a.2 ∂(fields r.k hk α (printedLaw r hr):Measure Pair))-_ 
  linarith only [hi,floor]

/-- Every one of the eight printed right endpoints has strictly positive
true SP functional at its specified finite trial law. -/
theorem printed_right_trial_positive (r : Trial) (hr : r∈trials) (hk : 2<r.k) :
    0<score r.k hk (bracket r.k).2.toNNReal (printedLaw r hr) := by
  have eqn := congrArg Prod.snd (bracket_printed r hr)
  change (bracket r.k).2=(r.right10:ℝ)/10^10 at eqn
  rw [eqn]
  have allRows : ∀ z∈trials,certifiesPositive z z.right=true :=
    (List.all_eq_true (l:=trials) (p:=fun z => certifiesPositive z z.right)).mp positive_printed_right
  have printedRate : r.right.Contains ((r.right10:ℝ)/10^10) := by
    have v := I.contains_rat (r.right10:ℤ) (10^10) (by decide)
    norm_num only [Int.cast_natCast,Int.cast_pow,Int.cast_ofNat,Int.reducePow,Int.cast_ofNat] at v ⊢
    convert v using 2
  exact positive_of_certificate r hr hk _ (by rw [Real.coe_toNNReal _ (by positivity)]; exact printedRate) (allRows r hr)

end SPA.SiteQuadrature

namespace SurveyPropagation

theorem common_score_le_selected {k : ℕ} (hk : 5≤k) {t : ℝ} (ht : t∈domain k) {η : ℝ → Law}
    (sel : isSelection k (by omega) η) {x : Law} (hx : Common.inClass k x) :
    score k (by omega) t.toNNReal x ≤ selectedScore k (by omega) η t := by
  have panel : ∃ p : PanelData k (by omega) t,p.carrier={y | Common.inClass k y} := by
    by_cases five : k=5
    · subst k
      obtain ⟨data⟩ := SPA.Global.verified_five_tests
      exact ⟨fivePanel data ht,rfl⟩
    · exact common_panel_ge_six (by omega) ht
  obtain ⟨p,cls⟩ := panel
  obtain ⟨y,hy,_,lim,unique⟩ := selected_from_moment_contraction k (by omega) t.toNNReal p.carrier
    p.compact p.N p.entry p.invariant p.q_nonneg p.q_lt_one p.w p.w_pos p.summable p.contraction
  have eqn := tendsto_nhds_unique lim (sel t ht).1
  have cap (z : Law) (hz : z∈p.carrier) : finiteInverse z ∧ inverseMoment z ≤ 11/4 := by
    rw [cls] at hz; exact hz.2.2
  apply selected_maximizes_of_ascent k (by omega) t.toNNReal p.carrier p.compact (η t) (eqn ▸ hy)
    p.invariant (eqn ▸ unique) ((score_continuous_on_cap k (by omega) t.toNNReal (11/4)).mono cap)
  · exact fun z hz => score_strict_ascent k (by omega) t.toNNReal (Real.toNNReal_pos.mpr (density_pos k (by omega) t ht)) z (cap z hz).1
  · rwa [cls]

theorem selected_right_positive_ge_five {k : ℕ} (hk : 5≤k) (η : ℝ → Law)
    (sel : isSelection k (by omega) η) : 0<selectedScore k (by omega) η (bracket k).2 := by
  by_cases big : 11≤k
  · exact (Common.large_signs big η sel).2
  have row : ∃ r∈SPA.trials,r.k=k := by
    have hi : k≤10 := by omega
    interval_cases k
    all_goals first | exact ⟨SPA.row5,by simp [SPA.trials],rfl⟩ | exact ⟨SPA.row6,by simp [SPA.trials],rfl⟩ |
      exact ⟨SPA.row7,by simp [SPA.trials],rfl⟩ | exact ⟨SPA.row8,by simp [SPA.trials],rfl⟩ |
      exact ⟨SPA.row9,by simp [SPA.trials],rfl⟩ | exact ⟨SPA.row10,by simp [SPA.trials],rfl⟩
  obtain ⟨r,hr,rfl⟩ := row
  obtain ⟨left,strict,right⟩ := bracket_in_domain r.k (by omega)
  exact (SPA.SiteQuadrature.printed_right_trial_positive r hr (by omega)).trans_le
    (common_score_le_selected hk ⟨(left.trans strict).le,right.le⟩ sel (TrialLaw.printed_common_mem r hr hk))

theorem convergence_and_zero_of_remaining_endpoint_signs
    (families : ∀ k (hk : 2<k), k≤4 → ∃ (n : ℕ) (P : Fin n → RegionalPanel k hk),
      (⋃ i,(P i).region)=domain k)
    (left : ∀ k (hk : 2<k), k≤10 → ∀ η : ℝ → Law, isSelection k hk η →
      selectedScore k hk η (bracket k).1<0)
    (right : ∀ k (hk : 2<k), k≤4 → ∀ η : ℝ → Law, isSelection k hk η →
      0<selectedScore k hk η (bracket k).2) : WeakConvergenceAndUniqueZero := by
  apply convergence_and_zero_of_remaining_three_four families
  intro k hk small η sel
  refine ⟨left k hk small η sel,?_⟩
  by_cases tiny : k≤4
  · exact right k hk tiny η sel
  · exact selected_right_positive_ge_five (by omega) η sel

end SurveyPropagation
