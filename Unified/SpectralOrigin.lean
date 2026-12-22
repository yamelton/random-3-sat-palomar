module
public import Unified.SpectralTable
import all Unified.SpectralTable
@[expose] public section


/-! The two-insertion calculation at an empty background. No transform
assumption is needed for this exact coefficient. -/
open Set MeasureTheory Filter
noncomputable section
namespace Stationarity.PoissonMix
open Signs AddClause

variable {Q R : Law} {d : ℕ} {ρ : ProbabilityMeasure UnitI} {r : ℝ}

theorem one_warning (hd : 1 ≤ d) (hq : PriorSurvival Q)
    (cq : Calibrated (Q : Measure Square)) (cr : Calibrated (R : Measure Square)) :
    conditioned d Q (raw d R) 1 = 1/2 * clauseCost d (warning d Q) R := by
  let f (p : Square) := bracket (1-(p.1:ℝ)) (1-(p.2:ℝ))
  have hm : Measurable f := by unfold f bracket; fun_prop
  rw [cond_one hq cq cr,site_swap, clauseCost,regroup hd,mulLaw_measure]
  rw [integral_map measurable_pairProduct.aemeasurable hm.aestronglyMeasurable]
  rfl

theorem inserted_series (hd : 1 ≤ d) (F : PriorFixed ρ d r) {A : Law}
    (hA : A ∈ admissible ρ) (hQ : Q ∈ admissible ρ) (hR : R ∈ admissible ρ) :
    HasSum (fun i => (1/2:ℝ) * momentWeight i * moment A i^d *
      (moment R i^d - moment Q i^d)) (conditioned d A (added d Q R) 1) := by
  have ha := priorSurvival_of_admissible hA F.below F.integrable
  have hs : PriorSurvival (warning d A) := ha.starClause A _
  have hc : Calibrated (warning d A : Measure Square) := starClause_calibrated hA.2 hA.2 _
  rw [cond_added ha hA.2 hQ.2 hR.2,one_warning hd ha hA.2 hR.2,one_warning hd ha hA.2 hQ.2,
    ← mul_sub]
  refine (((clauseCost_series hc hR.2 hs d).sub (clauseCost_series hc hQ.2 hs d)).mul_left
    (1/2:ℝ)).congr_fun ?_
  intro i
  rw [prior_moment_eq hR hQ]
  have e : moment (warning d A) i = moment A i ^ d := by
    rcases d with _|k
    · omega
    rw [warning,Nat.succ_sub_one,moment,starClause_moment,pow_succ']
    rfl
  rw [e]
  ring

theorem origin_series (hd : 1 ≤ d) (F : PriorFixed ρ d r)
    (hQ : Q ∈ admissible ρ) (hR : R ∈ admissible ρ) :
    HasSum (fun i => (1/2:ℝ) * momentWeight i * (moment R i^d - moment Q i^d)^2)
      (delta (delta (actual d Q R)) 0 0) := by
  have hq := priorSurvival_of_admissible hQ F.below F.integrable
  have hr := priorSurvival_of_admissible hR F.below F.integrable
  rw [delta,actual_right hq hQ.2 hr hR.2,actual_left hq hQ.2 hr hR.2]
  refine ((inserted_series hd F hR hQ hR).sub (inserted_series hd F hQ hQ hR)).congr_fun ?_
  intro i
  ring

theorem origin_nonneg (hd : 1 ≤ d) (F : PriorFixed ρ d r)
    (hQ : Q ∈ admissible ρ) (hR : R ∈ admissible ρ) :
    0 ≤ delta (delta (actual d Q R)) 0 0 := by
  rw [← (origin_series hd F hQ hR).tsum_eq]
  exact tsum_nonneg fun i => mul_nonneg (mul_nonneg (by norm_num)
    (momentWeight_pos i).le) (sq_nonneg _)

theorem origin_strict (hd : 1 ≤ d) (F : PriorFixed ρ d r)
    (hQ : Q ∈ admissible ρ) (hR : R ∈ admissible ρ) (hne : Q ≠ R) :
    0 < delta (delta (actual d Q R)) 0 0 := by
  obtain ⟨i,hi⟩ : ∃ i, moment R i ≠ moment Q i := by
    by_contra! h
    exact hne (moment_ext hR hQ (funext h)).symm
  have he : moment R i ^ d ≠ moment Q i ^ d := fun h =>
    hi ((pow_left_inj₀ (moment_unit R i).1 (moment_unit Q i).1 (by omega : d ≠ 0)).mp h)
  have s := origin_series hd F hQ hR
  rw [← s.tsum_eq]
  exact lt_of_lt_of_le
    (mul_pos (mul_pos (by norm_num : (0:ℝ) < 1/2) (momentWeight_pos i))
      (sq_pos_of_ne_zero (sub_ne_zero.mpr he)))
    (s.summable.le_tsum i fun j _ =>
      mul_nonneg (mul_nonneg (by norm_num) (momentWeight_pos j).le) (sq_nonneg _))

/-- Necessary normalization of any representing spectral measure. -/
theorem kernel_norm (hd : 1 ≤ d) (F : PriorFixed ρ d r)
    (hQ : Q ∈ admissible ρ) (hR : R ∈ admissible ρ) (D : Kernel (actual d Q R)) :
    HasSum (fun i => (1/2:ℝ) * momentWeight i * (moment R i^d - moment Q i^d)^2)
      (∫ x, (D.b x - D.a x)^2 ∂D.μ) := by
  have e := D.identity 0 0
  simp only [pow_zero,one_mul] at e
  rw [← e]
  exact origin_series hd F hQ hR

end Stationarity.PoissonMix
