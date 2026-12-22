module
public import SPAnalysis.FrequencyTail
import all SPAnalysis.FrequencyTail
public import SPAnalysis.FourierUpdates
import all SPAnalysis.FourierUpdates
@[expose] public section


noncomputable section
open MeasureTheory Set Filter
open scoped BigOperators Topology NNReal

namespace SurveyPropagation.Fourier

def topTerm (n : ℕ) (t : ℝ) := (3*t/2)^n/(n.factorial:ℝ)

private theorem topTerm_mono {T : ℝ} {n N : ℕ} (h : n≤N) (cap : (N:ℝ)≤3*T/2) (T0 : 0<T) :
    topTerm n T ≤ topTerm N T := by
  induction N,h using Nat.le_induction with
  | base => exact le_rfl
  | succ k hk ih =>
    have K : (k:ℝ)+1 ≤ 3*T/2 := by exact_mod_cast cap
    refine (ih (by linarith only [K])).trans ?_
    unfold topTerm
    rw [Nat.factorial_succ,pow_succ,Nat.cast_mul,Nat.cast_succ]
    apply (div_le_div_iff₀ (by positivity) (by positivity)).mpr
    have h := mul_le_mul_of_nonneg_left K (show 0≤(3*T/2)^k*(k.factorial:ℝ) by positivity)
    convert h using 1 <;> ring

private theorem power_growth (n : ℕ) {T t : ℝ} (T0 : 0<T) (Tt : T≤t) :
    (3*t/2)^n ≤ (3*T/2)^n*Real.exp ((n:ℝ)*(t-T)/T) := by
  have q := Real.add_one_le_exp ((t-T)/T)
  have base : 3*t/2 ≤ 3*T/2*Real.exp ((t-T)/T) := by
    have eqn : 3*T/2*((t-T)/T+1)=3*t/2 := by field_simp; ring
    rw [←eqn]; exact mul_le_mul_of_nonneg_left q (by positivity)
  have pp := pow_le_pow_left₀ (show 0≤3*t/2 by linarith only [T0,Tt]) base n
  rw [mul_pow,←Real.exp_nat_mul] at pp
  convert pp using 2 <;> ring

/-- The polynomial prefactor in the gamma bound grows slowly enough above
the cutoff to leave at least exp(-(t-T)/2) of exponential decay. -/
theorem frequency_envelope (c T t : ℝ) (N n : ℕ) (hn : n≤N) (TN : (N:ℝ)≤T)
    (Tp : 0<T) (Tt : T≤t) (hc : 3/2≤c) :
    9*(3*t/2)^n*Real.exp (-c*t)/(t*(n.factorial:ℝ)) ≤
      (9*topTerm N T/T*Real.exp (-c*T))*Real.exp (-(t-T)/2) := by
  have tp := Tp.trans_le Tt
  have hp := power_growth n Tp Tt
  have cc := topTerm_mono hn (by linarith only [TN,Tp]) Tp
  have nle : (n:ℝ) ≤ T := (Nat.cast_le.mpr hn).trans TN
  have gr : (n:ℝ)*(t-T)/T ≤ t-T := by
    apply (div_le_iff₀ Tp).mpr
    rw [mul_comm (t-T) T]
    exact mul_le_mul_of_nonneg_right nle (sub_nonneg.mpr Tt)
  have expbound : Real.exp ((n:ℝ)*(t-T)/T)*Real.exp (-c*t) ≤ Real.exp (-c*T)*Real.exp (-(t-T)/2) := by
    rw [←Real.exp_add,←Real.exp_add]
    apply Real.exp_le_exp.mpr
    nlinarith only [gr,mul_nonneg (sub_nonneg.mpr hc) (sub_nonneg.mpr Tt)]
  have normpow : topTerm n t ≤ topTerm n T*Real.exp ((n:ℝ)*(t-T)/T) := by
    dsimp only [topTerm]; rw [div_mul_eq_mul_div]
    exact div_le_div_of_nonneg_right hp (by positivity)
  have H := mul_le_mul_of_nonneg_right normpow (Real.exp_nonneg (-c*t))
  have ht0 : 0≤topTerm n T := by unfold topTerm; positivity
  have hj : topTerm n t*Real.exp (-c*t) ≤ topTerm N T*(Real.exp (-c*T)*Real.exp (-(t-T)/2)) := by
    rw [mul_assoc] at H
    exact H.trans (mul_le_mul cc expbound (mul_nonneg (Real.exp_nonneg _) (Real.exp_nonneg _)) (ht0.trans cc))
  have inv : 9/t ≤ 9/T := div_le_div_of_nonneg_left (by norm_num) Tp Tt
  have h := mul_le_mul inv hj (by unfold topTerm; positivity) (by positivity)
  convert h using 1 <;> unfold topTerm <;> field_simp <;> ring

theorem geometric_mesh_budget {δ : ℝ} (hδ : 0<δ) :
    HasSum (fun j : ℕ => δ*Real.exp (-(((j:ℝ)+1)*δ)/2)) (δ/(Real.exp (δ/2)-1)) ∧ δ/(Real.exp (δ/2)-1) ≤ 2 := by
  let a := Real.exp (-δ/2)
  have ap : 0<a := Real.exp_pos _
  have al : a<1 := Real.exp_lt_one_iff.mpr (by linarith only [hδ])
  have hs := (hasSum_geometric_of_lt_one ap.le al).mul_left (δ*a)
  have ea : a=(Real.exp (δ/2))⁻¹ := by unfold a; rw [←Real.exp_neg]; congr 1; ring
  have ep := Real.one_lt_exp_iff.mpr (half_pos hδ)
  have total : δ*a*(1-a)⁻¹=δ/(Real.exp (δ/2)-1) := by rw [ea]; field_simp
  rw [total] at hs
  refine ⟨hs.congr_fun (fun j => ?_),?_⟩
  · dsimp only [a]; rw [←Real.exp_nat_mul,mul_assoc,←Real.exp_add]; congr 2; ring
  · apply (div_le_iff₀ (sub_pos.mpr ep)).mpr
    linarith only [Real.add_one_le_exp (δ/2)]

/-- Absolute error from all positive mesh nodes strictly above the cutoff,
summed over all retained modes. The factor one half is the whole-line to
positive-line coefficient in both scalar formulas. -/
theorem mesh_tail_bound (K : ℕ → ℝ → ℝ) {δ T c : ℝ} (N : ℕ)
    (δp : 0<δ) (Tp : 0<T) (TN : (N:ℝ)≤T) (hc : 3/2 ≤ c)
    (bound : ∀ n≤N, ∀ t≥T, |K n t| ≤ 9*(3*t/2)^n*Real.exp (-c*t)/(t*(n.factorial:ℝ))) :
    let cell (j : ℕ) := δ/2*∑ n ∈ Finset.range (N+1), |K n (T+((j:ℝ)+1)*δ)|
    Summable cell ∧ (∑' j, cell j) ≤ 9*((N:ℝ)+1)*topTerm N T/T*Real.exp (-c*T) := by
  let P := 9*topTerm N T/T*Real.exp (-c*T)
  have p0 : 0≤P := by unfold P topTerm; positivity
  let C := ((N:ℝ)+1)*P/2
  have c0 : 0≤C := by dsimp [C]; positivity
  let cell (j : ℕ) := δ/2*∑ n ∈ Finset.range (N+1), |K n (T+((j:ℝ)+1)*δ)|
  have sn (j : ℕ) : 0≤cell j := by dsimp [cell]; positivity
  have cm (j : ℕ) : cell j ≤ C*(δ*Real.exp (-(((j:ℝ)+1)*δ)/2)) := by
    let t := T+((j:ℝ)+1)*δ
    have lt : T≤t := le_add_of_nonneg_right (by positivity)
    have each (n : ℕ) (hn : n ∈ Finset.range (N+1)) : |K n t| ≤ P*Real.exp (-(t-T)/2) := by
      have h := Nat.lt_succ_iff.mp (Finset.mem_range.mp hn)
      exact (bound n h t lt).trans (frequency_envelope c T t N n h TN Tp lt hc)
    have h := mul_le_mul_of_nonneg_left (Finset.sum_le_sum each) (div_nonneg δp.le (by norm_num : (0:ℝ)≤2))
    change cell j ≤ _
    refine h.trans_eq ?_
    simp only [Finset.sum_const,Finset.card_range,nsmul_eq_mul,Nat.cast_succ,t,add_sub_cancel_left,C]
    ring
  have hs := (geometric_mesh_budget δp).1.mul_left C
  have sum := Summable.of_nonneg_of_le sn cm hs.summable
  refine ⟨sum,(sum.tsum_le_tsum cm hs.summable).trans ?_⟩
  rw [hs.tsum_eq]
  exact (mul_le_mul_of_nonneg_left (geometric_mesh_budget δp).2 c0).trans_eq (by unfold C P; ring)

theorem moment_mesh_high_tail (ρ : ℝ≥0) (w : Law) (r N : ℕ) {δ T : ℝ}
    (δp : 0<δ) (Tp : 1≤T) (TN : (N:ℝ)≤T) (cut : 2*(N:ℝ)^2≤T^2) :
    let cell (j : ℕ) := δ/2*∑ n ∈ Finset.range (N+1), |momentSpectrum ρ w r (n,T+((j:ℝ)+1)*δ)|
    Summable cell ∧ (∑' j, cell j) ≤ 9*((N:ℝ)+1)*topTerm N T/T*Real.exp (-(Real.pi/2)*T) := by
  apply mesh_tail_bound (fun n t => momentSpectrum ρ w r (n,t)) N δp (zero_lt_one.trans_le Tp) TN (by linarith only [Real.pi_gt_three])
  intro n hn t ht
  have nlo : 0 ≤ (n:ℝ) := Nat.cast_nonneg _
  have cond := (mul_le_mul_of_nonneg_left (pow_le_pow_left₀ nlo (Nat.cast_le.mpr hn) 2) (by norm_num : (0:ℝ)≤2)).trans
    (cut.trans (pow_le_pow_left₀ (zero_le_one.trans Tp) ht 2))
  have high := integrand_high_frequency (Tp.trans ht) n (r+1) cond
  simp only [momentSpectrum,signedCoefficient,abs_mul,abs_of_nonneg (density_nonneg n t),
    abs_of_nonneg (show 0≤damping ρ w n t from Real.exp_nonneg _)]
  refine (mul_le_of_le_one_right (mul_nonneg (density_nonneg ..) (abs_nonneg _)) (damping_le_one ..)).trans ?_
  have head := mul_le_mul_of_nonneg_left (Complex.abs_re_le_norm (coefficient (node n t) (r+1))) (density_nonneg n t)
  exact head.trans (high.trans_eq (by congr 2; ring))

theorem site_mesh_high_tail (ρ : ℝ≥0) (w : Law) (N : ℕ) {δ T : ℝ}
    (δp : 0<δ) (Tp : 1≤T) (TN : (N:ℝ)≤T) (cut : 2*(N:ℝ)^2≤T^2) :
    let cell (j : ℕ) := δ/2*∑ n ∈ Finset.range (N+1), |siteSpectrum ρ w n (T+((j:ℝ)+1)*δ)|
    Summable cell ∧ (∑' j, cell j) ≤ 9*((N:ℝ)+1)*topTerm N T/T*Real.exp (-Real.pi*T) := by
  apply mesh_tail_bound (siteSpectrum ρ w) N δp (zero_lt_one.trans_le Tp) TN (by linarith only [Real.pi_gt_three])
  intro n hn t ht
  have cond := (mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (Nat.cast_nonneg n) (Nat.cast_le.mpr hn) 2) (by norm_num : (0:ℝ)≤2)).trans
    (cut.trans (pow_le_pow_left₀ (zero_le_one.trans Tp) ht 2))
  have high := normalized_density (Tp.trans ht) n cond
  have d0 := density_nonneg n t
  have tp := (zero_lt_one.trans_le Tp).trans_le ht
  have y0 : 0 ≤ damping ρ w n t := Real.exp_nonneg _
  have u := damping_le_one ρ w n t
  have rad : |damping ρ w n t-(if n=0 then 1 else 0)| ≤ 1 := by
    split <;> exact abs_le.mpr ⟨by linarith only [y0],by linarith only [u]⟩
  rw [siteSpectrum,abs_mul,abs_of_nonneg d0]
  refine (mul_le_of_le_one_right d0 rad).trans ?_
  apply (le_div_iff₀ (mul_pos tp (by positivity))).mpr
  have pw := Real.one_le_rpow (by norm_num : (1:ℝ) ≤ 2) (show 0≤(n:ℝ)/2 by positivity)
  have low := le_mul_of_one_le_right (show 0 ≤ density n t*(n.factorial:ℝ)*t by positivity) pw
  convert low.trans high using 1 <;> ring

end SurveyPropagation.Fourier
