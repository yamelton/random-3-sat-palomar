module
public import Unified.SpectralEndpoints
import all Unified.SpectralEndpoints
@[expose] public section


/-! A bound on the actual site mean at each pair of sign counts.
Calibration supplies nonnegativity. The logarithm of the inverse
prior survival on either sign supplies a linear upper bound. -/

open Set MeasureTheory Filter
noncomputable section
namespace Stationarity.PoissonMix
open Signs AddClause

def logPrior (p : Square) := logCost p.1

theorem log_row {Q : Law} (h : PriorSurvival Q) (d n : ℕ) :
    (∫ p, logPrior p ∂(fixedRow d Q n : Measure Square)) ≤
      n * Real.log (∫ p, invSurv p ∂(warning d Q : Measure Square)) := by
  let μ : Measure Square := fixedRow d Q n
  let m := ∫ p, invSurv p ∂μ
  have hc : ∀ᵐ p ∂μ, (p.1:ℝ) < 1 := fixed_safe h d n
  have hi : Integrable invSurv μ := (inverse_row h d n).1
  have hi' : Integrable logPrior μ := prior_log_integrable hc hi
  have hm : 1 ≤ m := by
    have e : (∫ _ : Square, (1:ℝ) ∂μ) ≤ m := by
      refine integral_mono_ae (integrable_const _) hi ?_
      filter_upwards [hc] with p hp
      exact one_le_inv₀ (sub_pos.mpr hp) |>.mpr (sub_le_self 1 p.1.property.1)
    simpa [μ] using e
  have hp : 0 < m := lt_of_lt_of_le zero_lt_one hm
  have e : (∫ p, logPrior p - Real.log m ∂μ) ≤
      (∫ p, invSurv p / m - 1 ∂μ) := by
    refine integral_mono_ae (hi'.sub (integrable_const _))
      ((hi.div_const m).sub (integrable_const _)) ?_
    filter_upwards [hc] with p h₀
    have hv : 0 < invSurv p := inv_pos.mpr (sub_pos.mpr h₀)
    have b := Real.log_le_sub_one_of_pos (div_pos hv hp)
    rw [Real.log_div hv.ne' hp.ne', invSurv, Real.log_inv] at b
    exact b
  rw [integral_sub hi' (integrable_const _),integral_sub (hi.div_const m)
    (integrable_const _),integral_div] at e
  change _ ≤ m / m - _ at e
  have hu : μ.real univ = 1 := by simp [μ]
  rw [div_self hp.ne', integral_const, integral_const, hu, one_smul, one_smul] at e
  have he : m = (∫ p, invSurv p ∂(warning d Q : Measure Square))^n :=
    (inverse_row h d n).2
  rw [he, Real.log_pow] at e
  exact sub_nonpos.mp (by simpa using e)

theorem site_rows {A B : Law} (ha : PriorSurvival A)
    (ca : Calibrated (A : Measure Square)) (cb : Calibrated (B : Measure Square)) :
    |∫ z, site z ∂(A : Measure Square).prod (B : Measure Square)| ≤
      ∫ p, logPrior p ∂(A : Measure Square) := by
  let f (p : Square) := bracket (1-(p.1:ℝ)) (1-(p.2:ℝ))
  have hm : Measurable f := by unfold f bracket; fun_prop
  have hc : Calibrated (mulLaw A B : Measure Square) := starClause_calibrated ca cb 1
  have hs := ha.mulLaw B
  have hi : Integrable f (mulLaw A B : Measure Square) :=
    clause_bracket_integrable hc hs.1 hs.2
  have h₀ : 0 ≤ ∫ p, f p ∂(mulLaw A B : Measure Square) := by
    rw [← show _ = ∫ p, f p ∂(mulLaw A B : Measure Square) from
      (clause_series hc hs.1 hs.2).tsum_eq]
    exact tsum_nonneg fun i => mul_nonneg (momentWeight_pos i).le
      (momentExcess_bounds hc (by omega) i.2).1
  have h₁ : (∫ p, f p ∂(mulLaw A B : Measure Square)) ≤
      ∫ p, logPrior p ∂(mulLaw A B : Measure Square) := by
    refine integral_mono_ae hi (prior_log_integrable hs.1 hs.2) ?_
    filter_upwards with p
    have h₀ := sub_nonneg.mpr p.2.property.2
    have hb := Real.log_nonpos h₀ (sub_le_self 1 p.2.property.1)
    have e := div_nonpos_of_nonpos_of_nonneg
      (mul_nonpos_of_nonneg_of_nonpos h₀ hb) (sub_nonneg.mpr p.1.property.2)
    change bracket _ _ ≤ -Real.log _
    unfold bracket
    linarith
  have hg : Measurable logPrior := by unfold logPrior logCost; fun_prop
  have iu : Integrable logPrior (mulLaw A B : Measure Square) :=
    prior_log_integrable hs.1 hs.2
  rw [mulLaw_measure,integrable_map_measure hg.aestronglyMeasurable
    measurable_pairProduct.aemeasurable] at iu
  have hv : Integrable logPrior (A : Measure Square) := prior_log_integrable ha.1 ha.2
  have iv : Integrable (fun z : Pair => logPrior z.1)
      ((A : Measure Square).prod (B : Measure Square)) := by
    simpa using hv.mul_prod (integrable_const (μ := (B : Measure Square)) (1:ℝ))
  have h₂ : (∫ p, logPrior p ∂(mulLaw A B : Measure Square)) ≤
      ∫ p, logPrior p ∂(A : Measure Square) := by
    rw [mulLaw_measure,integral_map measurable_pairProduct.aemeasurable hg.aestronglyMeasurable]
    apply le_trans (b := ∫ z : Pair, logPrior z.1 ∂(A : Measure Square).prod (B : Measure Square))
    · refine integral_mono_ae iu iv ?_
      filter_upwards [Measure.quasiMeasurePreserving_fst.ae ha.1] with z hz
      exact neg_le_neg (Real.log_le_log (sub_pos.mpr hz)
        (sub_le_sub_left (mul_le_of_le_one_right z.1.1.property.1 z.2.1.property.2) _))
    · simp [integral_fun_fst]
  rw [mulLaw_measure,integral_map measurable_pairProduct.aemeasurable hm.aestronglyMeasurable]
    at h₀ h₁
  change |∫ z, f (pairProduct z) ∂(A : Measure Square).prod (B : Measure Square)| ≤ _
  rw [abs_of_nonneg h₀]
  exact h₁.trans h₂

def axisBound (d : ℕ) (Q : Law) :=
  |Real.log (∫ p, invSurv p ∂(warning d Q : Measure Square))|

theorem conditioned_bound {Q : Law} (h : PriorSurvival Q) (hc : Calibrated (Q : Measure Square))
    (d n : ℕ) : |conditioned d Q site n| ≤ n * axisBound d Q := by
  let w (ij : ℕ × ℕ) := (Nat.choose n ij.1 : ℝ) / 2^n
  have hw : (∑ ij ∈ Finset.HasAntidiagonal.antidiagonal n, w ij) = 1 := by
    unfold w
    rw [← Finset.sum_div,Finset.Nat.sum_antidiagonal_eq_sum_range_succ
      (fun i _ => (Nat.choose n i : ℝ))]
    rw [← Nat.cast_sum,Nat.sum_range_choose,Nat.cast_pow,Nat.cast_ofNat,
      div_self (by positivity)]
  unfold conditioned
  refine (Finset.abs_sum_le_sum_abs _ _).trans ?_
  apply le_trans (b := ∑ ij ∈ Finset.HasAntidiagonal.antidiagonal n, w ij * (n * axisBound d Q))
  · refine Finset.sum_le_sum fun ij hij => ?_
    have hw' : 0 ≤ w ij := by unfold w; positivity
    rw [abs_mul,abs_of_nonneg hw']
    refine mul_le_mul_of_nonneg_left ?_ hw'
    have h₀ : PriorSurvival (fixedRow d Q ij.1) :=
      ⟨fixed_safe h d _,(inverse_row h d _).1⟩
    refine (site_rows h₀ (fixedRow_calibrated hc d _) (fixedRow_calibrated hc d ij.2)).trans
      ((log_row h d _).trans ?_)
    have hl := Finset.HasAntidiagonal.mem_antidiagonal.mp hij
    have le : (ij.1:ℝ) ≤ n := Nat.cast_le.mpr (by omega)
    exact (mul_le_mul_of_nonneg_left (le_abs_self _) (Nat.cast_nonneg _)).trans
      (mul_le_mul_of_nonneg_right le (abs_nonneg _))
  · rw [← Finset.sum_mul,hw,one_mul]

/-- A convex array along every fixed-total diagonal achieves its
maximum at one of the two ends of the diagonal. -/
theorem convex_end {H : Table} (hd : ∀ i j, 0 ≤ delta (delta H) i j) (i j : ℕ) :
    H i j ≤ max (H (i+j) 0) (H 0 (i+j)) := by
  have right : ∀ p q : ℕ, 0 ≤ delta H p q → H (p+1) q ≤ H 0 (p+1+q) := by
    intro p
    induction p with
    | zero =>
      intro q h
      rw [show 0 + 1 + q = q + 1 by omega]
      exact sub_nonneg.mp h
    | succ p ih =>
      intro q h
      have k := sub_nonneg.mp (hd p q)
      rw [show p.succ+1+q = p+1+(q+1) by omega]
      exact (sub_nonneg.mp h).trans (ih (q+1) (h.trans k))
  induction j generalizing i with
  | zero => exact le_max_left _ _
  | succ j ih =>
    by_cases h : 0 ≤ delta H i j
    · have h₁ : H i (j+1) ≤ H 0 (i+(j+1)) := by
        cases i with
        | zero => simp
        | succ i =>
          have k := sub_nonneg.mp (hd i j)
          exact right i (j+1) (h.trans k)
      exact h₁.trans (le_max_right _ _)
    · rw [show i+j.succ = i+1+j by omega]
      exact (sub_nonpos.mp (le_of_not_ge h)).trans (ih (i+1))

theorem axis_to_growth {H : Table} {U K : ℝ} (hu : 0 ≤ U) (hk : 0 ≤ K)
    (left : ∀ n : ℕ, |H n 0| ≤ n * U) (right : ∀ n : ℕ, |H 0 n| ≤ n * U)
    (diff : ∀ i j, |delta (delta H) i j| ≤ K) : Growth H := by
  have B : ∀ G : Table, (∀ n : ℕ, G n 0 ≤ n * U) → (∀ n : ℕ, G 0 n ≤ n * U) →
      (∀ i j, -K ≤ delta (delta G) i j) →
      ∀ i j, G i j ≤ ((i:ℝ)+j)*U + (i:ℝ)*j*K := by
    intro G l r g i j
    let T : Table := fun p q => G p q - p * (q:ℝ) * K
    have e : ∀ p q, 0 ≤ delta (delta T) p q := by
      intro p q
      have hh := g p q
      simp only [delta,T] at hh ⊢
      push_cast
      linarith only [hh,hk]
    have lt : T (i+j) 0 ≤ ((i:ℝ)+j)*U := by simpa [T] using l (i+j)
    have rt : T 0 (i+j) ≤ ((i:ℝ)+j)*U := by simpa [T] using r (i+j)
    exact sub_le_iff_le_add.mp ((convex_end e i j).trans (max_le lt rt))
  have pos := B H (fun n => (abs_le.mp (left n)).2) (fun n => (abs_le.mp (right n)).2)
    (fun p q => (abs_le.mp (diff p q)).1)
  have neg := B (fun p q => -H p q)
    (fun n => (neg_le_abs _).trans (left n)) (fun n => (neg_le_abs _).trans (right n))
    (fun p q => by
      have e := (abs_le.mp (diff p q)).2
      simp only [delta] at e ⊢
      linarith only [e])
  have b : ∀ k : ℕ, (k:ℝ) ≤ 2^k := by
    intro k
    induction k with
    | zero => norm_num
    | succ k ih =>
      rw [pow_succ]; push_cast
      linarith [one_le_pow₀ (show (1:ℝ) ≤ 2 by norm_num) (n := k)]
  refine ⟨U+K, add_nonneg hu hk, fun i j => ?_⟩
  have hab := abs_le.mpr ⟨neg_le.mp (neg i j), pos i j⟩
  refine hab.trans ?_
  have h₁ : (i:ℝ) + j ≤ 2^(i+j) := by simpa using b (i+j)
  have h₂ : (i:ℝ)*j ≤ 2^(i+j) := by
    rw [pow_add]
    exact mul_le_mul (b i) (b j) (Nat.cast_nonneg _) (by positivity)
  rw [add_mul U K,mul_comm U,mul_comm K]
  exact add_le_add (mul_le_mul_of_nonneg_right h₁ hu) (mul_le_mul_of_nonneg_right h₂ hk)

theorem kernel_growth {H : Table} (D : Kernel H) {d : ℕ} {Q R : Law}
    (hQ : PriorSurvival Q) (cQ : Calibrated (Q : Measure Square))
    (hR : PriorSurvival R) (cR : Calibrated (R : Measure Square))
    (old : ∀ n, H n 0 = conditioned d Q site n)
    (fresh : ∀ n, H 0 n = conditioned d R site n) : Growth H := by
  let U := max (axisBound d Q) (axisBound d R)
  have hu : 0 ≤ U := (abs_nonneg _).trans (le_max_left _ _)
  let K := ∫ x, (D.b x - D.a x)^2 ∂D.μ
  have hk : 0 ≤ K := integral_nonneg fun x => sq_nonneg _
  apply axis_to_growth hu hk
  · intro n
    rw [old]
    exact (conditioned_bound hQ cQ d n).trans
      (mul_le_mul_of_nonneg_left (le_max_left _ _) (Nat.cast_nonneg _))
  · intro n
    rw [fresh]
    exact (conditioned_bound hR cR d n).trans
      (mul_le_mul_of_nonneg_left (le_max_right _ _) (Nat.cast_nonneg _))
  intro i j
  rw [D.identity,← Real.norm_eq_abs]
  refine norm_integral_le_of_norm_le D.square ?_
  filter_upwards [D.ha,D.hb] with x hx hy
  rw [Real.norm_eq_abs,abs_mul,abs_mul,abs_pow,abs_pow,abs_of_nonneg (sq_nonneg (D.b x - D.a x))]
  exact mul_le_of_le_one_left (sq_nonneg _)
    (mul_le_one₀ (pow_le_one₀ (abs_nonneg _) hx) (by positivity)
      (pow_le_one₀ (abs_nonneg _) hy))

end Stationarity.PoissonMix
