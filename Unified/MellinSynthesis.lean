module
public import MeasurePort
public import Unified.MellinEigen
import all Unified.MellinEigen
@[expose] public section


/-! Spectral synthesis commutes with arbitrary numbers of independent
whole-clause insertions. No cutoff on the prior is used. -/
noncomputable section
namespace Stationarity.PoissonMix
open MeasureTheory Set Filter Signs AddClause Function
open scoped NNReal
variable {Q R : Law} {z u : Pair}

/-- Both baseline products are positive. Posterior products may vanish. -/
def Safe (z : Pair) : Prop := (z.1.1:ℝ) < 1 ∧ (z.2.1:ℝ) < 1

theorem safe_zero : Safe 0 := by simp [Safe]

theorem Safe.merge (hz : Safe z) (hu : Safe u) : Safe (PoissonMix.merge z u) := by
  have g (a b : Square) (ha : (a.1:ℝ) < 1) (hb : (b.1:ℝ) < 1) :
      ((glue (a,b)).1:ℝ) < 1 := by
    simp only [glue,flipPair,flipUnit,pairProduct]
    exact sub_lt_self _ (mul_pos (sub_pos.mpr ha) (sub_pos.mpr hb))
  exact ⟨g _ _ hz.1 hu.1,g _ _ hz.2 hu.2⟩

theorem safe_kick (d : ℕ) (hp : PriorSurvival Q) : ∀ᵐ u ∂kick d Q, Safe u := by
  have m : MeasurableSet {u | Safe u} :=
    (measurableSet_lt (measurable_subtype_coe.comp (measurable_fst.comp measurable_fst))
      measurable_const).inter
    (measurableSet_lt (measurable_subtype_coe.comp (measurable_fst.comp measurable_snd))
      measurable_const)
  have hs : PriorSurvival (warning d Q) := hp.starClause Q (d-1)
  rw [kick, Measure.ae_smul_measure_iff (by norm_num : (1/2:ℝ≥0) ≠ 0),ae_add_measure_iff,
    ae_map_iff (show Measurable (fun p : Square => (p,(0:Square))) by fun_prop).aemeasurable m,
    ae_map_iff (show Measurable (fun p : Square => ((0:Square),p)) by fun_prop).aemeasurable m]
  exact ⟨hs.1.mono fun _ h => ⟨h,safe_zero.2⟩,hs.1.mono fun _ h => ⟨safe_zero.1,h⟩⟩

theorem safe_iter (d : ℕ) (hp : PriorSurvival Q) {f g : Pair → ℝ}
    (h : ∀ z, Safe z → f z = g z) (i : ℕ) :
    ∀ z, Safe z → ((shift (kick d Q))^[i] f) z = ((shift (kick d Q))^[i] g) z := by
  induction i with
  | zero => exact h
  | succ i ih =>
    intro z hz
    rw [iterate_succ_apply',iterate_succ_apply']
    exact integral_congr_ae ((safe_kick d hp).mono fun u hu => ih _ (hz.merge hu))

namespace Spectrum
variable (S : Spectrum) {g : S.Ω → ℝ}

def synth (g : S.Ω → ℝ) (z : Pair) := ∫ x, S.w x z * g x ∂S.μ

theorem move (d : ℕ) (hp : PriorSurvival Q) (hg : Integrable g S.μ) :
    shift (kick d Q) (S.synth g) = S.synth (fun x => S.value d Q x * g x) := by
  funext z
  have m : Measurable (fun t : Pair × S.Ω => S.w t.2 (merge z t.1)) := by
    have H : Measurable (fun t : Pair × S.Ω => (t.2,merge z t.1)) :=
      measurable_snd.prodMk ((merge_z z).comp measurable_fst)
    have combined := S.wm.comp H
    exact combined
  have hi : Integrable (uncurry (fun u x => S.w x (merge z u) * g x))
      ((kick d Q).prod S.μ) := by
    refine (((kick_gauge d hp).const_mul (gauge z)).mul_prod hg.norm).mono'
      (m.aestronglyMeasurable.mul (hg.aestronglyMeasurable.comp_quasiMeasurePreserving Measure.quasiMeasurePreserving_snd)) ?_
    refine Eventually.of_forall fun t => ?_
    simp only [uncurry_def, norm_mul,Real.norm_eq_abs]
    exact mul_le_mul_of_nonneg_right
      (((S.band t.2).wave_le _).trans (gauge_merge z t.1)) (abs_nonneg _)
  unfold shift synth
  rw [integral_integral_swap hi]
  apply integral_congr_ae
  refine Eventually.of_forall fun x => ?_
  dsimp only [w,value]
  rw [integral_mul_const,← shift,(S.band x).eigen d hp]
  ring

theorem mul_integrable (d : ℕ) (hp : PriorSurvival Q) (hc : Calibrated (Q : Measure Square))
    (hg : Integrable g S.μ) (i : ℕ) :
    Integrable (fun x => S.value d Q x ^ i * g x) S.μ := by
  refine hg.mulByBounded ((S.vm d Q).pow_const i).aestronglyMeasurable ⟨1,fun x => ?_⟩
  rw [Real.norm_eq_abs,abs_pow]
  exact pow_le_one₀ (abs_nonneg _) ((S.band x).bound d hp hc)

theorem iter (d : ℕ) (hp : PriorSurvival Q) (hc : Calibrated (Q : Measure Square))
    (hg : Integrable g S.μ) (i : ℕ) :
    (shift (kick d Q))^[i] (S.synth g) = S.synth (fun x => S.value d Q x ^ i * g x) := by
  induction i with
  | zero => simp
  | succ i ih =>
    rw [iterate_succ_apply',ih,S.move d hp (S.mul_integrable d hp hc hg i)]
    simp only [pow_succ',mul_assoc]

theorem average (d : ℕ) (hp : PriorSurvival Q) (hc : Calibrated (Q : Measure Square))
    (hr : PriorSurvival R) (cr : Calibrated (R : Measure Square))
    (hg : Integrable g S.μ) (f : Pair → ℝ) (he : ∀ z, Safe z → f z = S.synth g z) (i j : ℕ) :
    sequence (kick d Q) (kick d R) f i j =
      ∫ x, S.value d Q x ^ i * S.value d R x ^ j * g x ∂S.μ := by
  rw [sequence,safe_iter d hp (safe_iter d hr he j) i _ safe_zero,S.iter d hr cr hg,
    S.iter d hp hc (S.mul_integrable d hr cr hg j)]
  simp [synth,w,mul_assoc]

end Spectrum
end Stationarity.PoissonMix
