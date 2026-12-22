module
public import Stationarity.LogSeries
import all Stationarity.LogSeries
@[expose] public section


/-!
# No atom at one and finiteness of the report log cost

The scalar implications of the stationary warning recursion in Proposition
B.4. The recurrence and strict cap are parameters. Lean's convention
`Real.log 0 = 0` means that no atom at one is a separate conclusion and
cannot be inferred from integrability of the log alone.
-/
open MeasureTheory Filter Set Topology
namespace Stationarity
noncomputable section

def atomOne (μ : Measure Square) := μ.real {p : Square | (p.2:ℝ) = 1}
def truncMean (μ : Measure Square) (R : ℝ) :=
  ∫ p : Square, min R (logCost p.2) ∂μ
def logTail (μ : Measure Square) (B : ℝ) :=
  μ.real {p : Square | B < logCost p.2}

variable {μ : Measure Square} [IsProbabilityMeasure μ]

theorem atomOne_le_moment (μ : Measure Square) [IsProbabilityMeasure μ] (N : ℕ) :
    atomOne μ ≤ mixedMoment μ N 0 := by
  let s := {p : Square | (p.2 : ℝ) = 1}
  have hs : MeasurableSet s := measurableSet_eq_fun
    (measurable_subtype_coe.comp measurable_snd) measurable_const
  have hc : Continuous (fun p : Square => (p.2:ℝ)^N) :=
    (continuous_subtype_val.comp continuous_snd).pow N
  have hi : Integrable (fun p : Square => (p.2:ℝ)^N) μ :=
    hc.integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace _)
  simp only [mixedMoment,pow_zero,mul_one]
  change μ.real s ≤ _
  rw [← integral_indicator_one hs]
  refine integral_mono_of_nonneg ?_ hi ?_
  · exact Filter.Eventually.of_forall (fun p => Set.indicator_nonneg (fun _ _ => zero_le_one) p)
  · apply Filter.Eventually.of_forall
    intro p
    by_cases h : p ∈ s
    · rw [indicator_of_mem h]
      change (1:ℝ) ≤ (p.2:ℝ)^N
      rw [show (p.2:ℝ) = 1 from h, one_pow]
    · rw [indicator_of_not_mem h]
      exact pow_nonneg p.2.property.1 _

theorem no_atom {lam : ℝ} (hlam : 0 < lam)
    (hself : atomOne μ ≤ lam * (atomOne μ)^2)
    {N : ℕ} (hcap : mixedMoment μ N 0 < 1 / lam) :
    ∀ᵐ p ∂μ, (p.2:ℝ) < 1 := by
  have hlt : lam * atomOne μ < 1 :=
    (lt_div_iff₀' hlam).mp ((atomOne_le_moment μ N).trans_lt hcap)
  have hz : atomOne μ = 0 := by
    rcases (show 0 ≤ atomOne μ from measureReal_nonneg).eq_or_lt with he|hp
    · exact he.symm
    · have h := mul_lt_mul_of_pos_right hlt hp
      linarith
  apply ae_iff.mpr
  apply measure_mono_null _ ((measureReal_eq_zero_iff (measure_ne_top _ _)).mp hz)
  intro p hp
  exact le_antisymm p.2.property.2 (le_of_not_gt hp)

theorem logCost_nonneg (x : UnitI) : 0 ≤ logCost x :=
  neg_nonneg.mpr (Real.log_nonpos (sub_nonneg.mpr x.property.2) (sub_le_self 1 x.property.1))

theorem logCost_report_measurable : Measurable (fun p : Square => logCost p.2) :=
  (measurable_const.sub (measurable_subtype_coe.comp measurable_snd)).log.neg

theorem tendsto_logTail (μ : Measure Square) [IsProbabilityMeasure μ] :
    Tendsto (logTail μ) atTop (𝓝 0) := by
  let s (B : ℝ) := {p : Square | B < logCost p.2}
  have hs (B : ℝ) : MeasurableSet (s B) :=
    measurableSet_lt measurable_const logCost_report_measurable
  have hm : Antitone s := fun _ _ h _ hp => h.trans_lt hp
  have h0 : (⋂ B, s B) = ∅ := by
    ext p
    simp only [mem_iInter, s, mem_setOf_eq, mem_empty_iff_false, iff_false]
    exact fun h => (lt_irrefl _ (h (logCost p.2)))
  have ht := tendsto_measure_iInter_atTop
    (μ := μ) (fun B => (hs B).nullMeasurableSet) hm ⟨0, measure_ne_top _ _⟩
  rw [h0,measure_empty] at ht
  have ht' := (ENNReal.tendsto_toReal ENNReal.zero_ne_top).comp ht
  rw [ENNReal.toReal_zero] at ht'
  exact ht'

theorem uniform_truncMean {C : ℝ} (_hC : 0 < C)
    (hrec : ∀ R B : ℝ, 0 < R → 0 < B →
      truncMean μ R ≤ C * (B + logTail μ B * truncMean μ R)) :
    ∃ M : ℝ, ∀ R : ℝ, 0 < R → truncMean μ R ≤ M := by
  have h₀ : Tendsto (fun B => C * logTail μ B) atTop (𝓝 0) := by
    simpa only [mul_zero] using (tendsto_logTail μ).const_mul C
  obtain ⟨B,hB,hsmall⟩ := ((eventually_gt_atTop (0:ℝ)).and
    (h₀.eventually (gt_mem_nhds zero_lt_one))).exists
  refine ⟨C * B / (1 - C * logTail μ B), ?_⟩
  intro R hR
  apply (le_div_iff₀ (sub_pos.mpr hsmall)).mpr
  linarith only [hrec R B hR hB]

theorem report_log_integrable {C : ℝ} (hC : 0 < C)
    (hrec : ∀ R B : ℝ, 0 < R → 0 < B →
      truncMean μ R ≤ C * (B + logTail μ B * truncMean μ R)) :
    Integrable (fun p : Square => logCost p.2) μ := by
  obtain ⟨M,hM⟩ := uniform_truncMean hC hrec
  let f (n : ℕ) (p : Square) := min ((n:ℝ)+1) (logCost p.2)
  have hf (n : ℕ) : Measurable (f n) := measurable_const.min logCost_report_measurable
  have hpos (n : ℕ) (p : Square) : 0 ≤ f n p :=
    le_min (by positivity) (logCost_nonneg p.2)
  have hi (n : ℕ) : Integrable (f n) μ :=
    (integrable_const ((n:ℝ)+1)).mono' (hf n).aestronglyMeasurable
      (Filter.Eventually.of_forall (fun p =>
        (Real.norm_of_nonneg (hpos n p)).trans_le (min_le_left _ _)))
  let g (n : ℕ) (p : Square) := ENNReal.ofReal (f n p)
  have hm : Monotone g := by
    intro n m hnm p
    exact ENNReal.ofReal_le_ofReal (min_le_min
      (add_le_add_right (Nat.cast_le.mpr hnm : (n:ℝ) ≤ (m:ℝ)) _) le_rfl)
  have hsup (p : Square) : ENNReal.ofReal (logCost p.2) ≤ ⨆ n, g n p := by
    obtain ⟨n,hn⟩ := exists_nat_gt (logCost p.2)
    refine le_iSup_of_le n (ENNReal.ofReal_le_ofReal ?_)
    exact le_min (by linarith) le_rfl
  refine ⟨logCost_report_measurable.aestronglyMeasurable,
    (hasFiniteIntegral_iff_ofReal (Filter.Eventually.of_forall
      (fun p : Square => logCost_nonneg p.2))).mpr ?_⟩
  refine lt_of_le_of_lt (lintegral_mono hsup) ?_
  rw [lintegral_iSup (fun n => (hf n).ennreal_ofReal) hm]
  refine lt_of_le_of_lt (iSup_le (fun n => ?_)) (ENNReal.ofReal_lt_top (r := M))
  rw [← ofReal_integral_eq_lintegral_ofReal (hi n) (Filter.Eventually.of_forall (hpos n))]
  exact ENNReal.ofReal_le_ofReal (hM ((n:ℝ)+1) (by positivity))

end
end Stationarity
