module
public import SPAnalysis.RightTrialScores
import all SPAnalysis.RightTrialScores
public import SPAnalysis.PrintedPanels
import all SPAnalysis.PrintedPanels
@[expose] public section


noncomputable section
open MeasureTheory Set Filter
open scoped NNReal Topology
namespace SurveyPropagation

/-- Each printed carrier, including its inverse-moment cap, is preserved by
mixtures. This supplies the segment hypothesis in the residual estimate. -/
theorem TrialLaw.smallCarrier_mixed {k i : ℕ} {M : ℝ} {x y : Law}
    (hx : x∈smallCarrier k i M) (hy : y∈smallCarrier k i M) (s : Icc (0:ℝ) 1) :
    mixedWarnings x y s∈smallCarrier k i M := by
  unfold smallCarrier at hx hy ⊢
  split at hx <;> rename_i eqn
  · exact False.elim hx
  · rw [eqn] at hy
    have upper {a b c : ℝ} (ha : a≤c) (hb : b≤c) : (1-(s:ℝ))*a+(s:ℝ)*b≤c := by
      linarith only [mul_le_mul_of_nonneg_left ha (sub_nonneg.mpr s.2.2),mul_le_mul_of_nonneg_left hb s.2.1]
    have lower {a b c : ℝ} (ha : c≤a) (hb : c≤b) : c≤(1-(s:ℝ))*a+(s:ℝ)*b := by
      linarith only [mul_le_mul_of_nonneg_left ha (sub_nonneg.mpr s.2.2),mul_le_mul_of_nonneg_left hb s.2.1]
    refine ⟨?_,mixedWarnings_finite x y s hx.2.1 hy.2.1,?_⟩
    · intro f hf
      have m : moment (mixedWarnings x y s) f.1=(1-(s:ℝ))*moment x f.1+(s:ℝ)*moment y f.1 :=
        mixedWarnings_integral x y s _ (integrable_monomial x _) (integrable_monomial y _)
      rw [m]
      exact ⟨lower (hx.1 f hf).1 (hy.1 f hf).1,upper (hx.1 f hf).2 (hy.1 f hf).2⟩
    · rw [mixedWarnings_inverse x y s hx.2.1 hy.2.1]; exact upper hx.2.2 hy.2.2

private theorem small_trial_le_selected {k i : ℕ} (hk : 2<k) {t M : ℝ} (ht : t∈domain k)
    (p : PanelData k hk t) (carrier : p.carrier=TrialLaw.smallCarrier k i M)
    {η : ℝ → Law} (sel : isSelection k hk η) {x : Law} (hx : x∈TrialLaw.smallCarrier k i M) :
    score k hk t.toNNReal x ≤ selectedScore k hk η t := by
  obtain ⟨y,hy,_,lim,unique⟩ := selected_from_moment_contraction k hk t.toNNReal p.carrier
    p.compact p.N p.entry p.invariant p.q_nonneg p.q_lt_one p.w p.w_pos p.summable p.contraction
  have eqn := tendsto_nhds_unique lim (sel t ht).1
  have cap (z : Law) (hz : z∈p.carrier) : finiteInverse z ∧ inverseMoment z≤M :=
    TrialLaw.smallCarrier_cap (carrier ▸ hz)
  apply selected_maximizes_of_ascent k hk t.toNNReal p.carrier p.compact (η t) (eqn ▸ hy)
    p.invariant (eqn ▸ unique) ((score_continuous_on_cap k hk t.toNNReal M).mono cap)
  · exact fun z hz => score_strict_ascent k hk t.toNNReal (Real.toNNReal_pos.mpr (density_pos k hk t ht)) z (cap z hz).1
  · rwa [carrier]

theorem three_right_of_endpoint_panel (p : PanelData 3 (by decide) (bracket 3).2)
    (carrier : p.carrier=TrialLaw.smallCarrier 3 33 (14/3))
    {η : ℝ → Law} (sel : isSelection 3 (by decide) η) :
    0<selectedScore 3 (by decide) η (bracket 3).2 := by
  obtain ⟨l,lr,u⟩ := bracket_in_domain 3 (by decide)
  have a := SPA.SiteQuadrature.printed_right_trial_positive SPA.row3 (by simp [SPA.trials]) (by decide)
  exact a.trans_le (small_trial_le_selected (by decide) ⟨(l.trans lr).le,u.le⟩ p carrier sel
    TrialLaw.printed_three_mem.mem_carrier)

theorem four_right_of_endpoint_panel (p : PanelData 4 (by decide) (bracket 4).2)
    (carrier : p.carrier=TrialLaw.smallCarrier 4 6 5)
    {η : ℝ → Law} (sel : isSelection 4 (by decide) η) :
    0<selectedScore 4 (by decide) η (bracket 4).2 := by
  obtain ⟨l,lr,u⟩ := bracket_in_domain 4 (by decide)
  have a := SPA.SiteQuadrature.printed_right_trial_positive SPA.row4 (by simp [SPA.trials]) (by decide)
  exact a.trans_le (small_trial_le_selected (by decide) ⟨(l.trans lr).le,u.le⟩ p carrier sel
    TrialLaw.printed_four_mem.mem_carrier)

end SurveyPropagation
