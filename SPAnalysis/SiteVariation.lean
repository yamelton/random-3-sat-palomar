module
public import SPAnalysis.SiteSeries
import all SPAnalysis.SiteSeries
public import SPAnalysis.Envelope
import all SPAnalysis.Envelope
public import Mathlib.Analysis.Calculus.SmoothSeries
@[expose] public section


noncomputable section
open MeasureTheory Set Filter
open scoped Topology NNReal BigOperators

namespace SurveyPropagation

private def weight (n j : ℕ) : ℝ := (-1:ℝ)^j * n.choose j

private theorem complement_pow (v : ℝ) (n : ℕ) :
    (1-v)^n = ∑ j ∈ Finset.range (n+1), weight n j*v^j := by
  rw [show 1-v=(-1)*v+1 by ring,add_pow]
  apply Finset.sum_congr rfl
  intro j _
  simp [weight]
  ring

private theorem bounded_factor_power {X : Type*} [MeasurableSpace X] (μ : ProbabilityMeasure X)
    (g : X → Factor) (hg : Measurable g) (j : ℕ) : Integrable (fun x => (g x:ℝ)^j) (μ : Measure X) := by
  apply (integrable_const (μ := (μ : Measure X)) (1:ℝ)).mono' ((measurable_subtype_coe.comp hg).pow_const j).aestronglyMeasurable
  apply ae_of_all
  intro x
  change ‖(g x:ℝ)^j‖ ≤ 1
  rw [Real.norm_eq_abs,abs_of_nonneg (pow_nonneg (g x).2.1.le _)]
  exact pow_le_one₀ (g x).2.1.le (g x).2.2

private theorem integrated_binomial {X : Type*} [MeasurableSpace X] (μ : ProbabilityMeasure X)
    (g : X → Factor) (hg : Measurable g) (n : ℕ) :
    (∫ x, (1-(g x:ℝ))^n ∂(μ : Measure X)) = ∑ j ∈ Finset.range (n+1), weight n j*(∫ x, (g x:ℝ)^j ∂(μ : Measure X)) := by
  simp_rw [complement_pow]
  rw [integral_finset_sum _ (fun j _ => (bounded_factor_power μ g hg j).const_mul (weight n j))]
  simp only [integral_const_mul]

def warningPower (w : Law) (j : ℕ) : ℝ := ∫ p, (1-(p:ℝ))^j ∂(w : Measure Message)

private theorem sign_power (rate : ℝ≥0) (w : Law) (j : ℕ) :
    (∫ a : Factor, (a:ℝ)^j ∂(signLaw rate w : Measure Factor)) = Real.exp ((rate:ℝ)*(warningPower w j - 1)) := by
  apply (compound_transform rate w (fun a : Factor => (a:ℝ)^j) (fun p : Message => (1-(p:ℝ))^j)
    (by fun_prop) (fun a => pow_nonneg a.2.1.le _) _ (fun p => pow_nonneg (sub_pos.mpr p.2.2).le _) _).2
  · apply (integrable_const (μ := (w : Measure Message)) (1:ℝ)).mono' (by fun_prop)
    exact ae_of_all _ fun p => by rw [Real.norm_eq_abs,abs_of_nonneg (pow_nonneg (sub_pos.mpr p.2.2).le _)]; exact pow_le_one₀ (sub_pos.mpr p.2.2).le (sub_le_self _ p.2.1)
  · intro n a
    change (∏ i, (1-(a i:ℝ)))^j = ∏ i, (1-(a i:ℝ))^j
    rw [Finset.prod_pow]

@[fun_prop] private theorem measurable_insert : Measurable (fun z : Factor × Message => insert z.1 z.2) := by unfold insert; fun_prop

def addedComplement (rate : ℝ≥0) (w : Law) : Law :=
  ((signLaw rate w).prod w).map (measurable_signComplement.comp measurable_insert).aemeasurable

private theorem base_polynomial (rate : ℝ≥0) (w : Law) (n : ℕ) :
    moment (complementLaw rate w) n = ∑ j ∈ Finset.range (n+1), weight n j*Real.exp ((rate:ℝ)*(warningPower w j-1)) := by
  unfold complementLaw moment
  rw [ProbabilityMeasure.toMeasure_map,integral_map measurable_signComplement.aemeasurable (by fun_prop : AEStronglyMeasurable (fun p : Message => (p:ℝ)^n) _)]
  simpa only [id_eq,sign_power,signComplement] using integrated_binomial (signLaw rate w) id measurable_id n

private theorem added_polynomial (rate : ℝ≥0) (w : Law) (n : ℕ) :
    moment (addedComplement rate w) n = ∑ j ∈ Finset.range (n+1), weight n j*(Real.exp ((rate:ℝ)*(warningPower w j-1))*warningPower w j) := by
  unfold addedComplement moment
  rw [ProbabilityMeasure.toMeasure_map,integral_map (measurable_signComplement.comp measurable_insert).aemeasurable (by fun_prop : AEStronglyMeasurable (fun p : Message => (p:ℝ)^n) _)]
  change (∫ x, (1-(insert x.1 x.2:ℝ))^n ∂(((signLaw rate w).prod w : ProbabilityMeasure (Factor × Message)) : Measure (Factor × Message))) = _
  rw [integrated_binomial ((signLaw rate w).prod w) (fun z => insert z.1 z.2) measurable_insert]
  apply Finset.sum_congr rfl
  intro j _
  congr 1
  change (∫ ab : Factor × Message, ((ab.1:ℝ)*(1-(ab.2:ℝ)))^j ∂(signLaw rate w : Measure Factor).prod (w : Measure Message)) = _
  simp_rw [mul_pow]
  rw [integral_prod_mul (fun a : Factor => (a:ℝ)^j) (fun p : Message => (1-(p:ℝ))^j), sign_power]
  rfl

/-- For every order the rate derivative of a genuine sign-complement moment
is exactly the change on adding one independent warning. -/
theorem complement_moment_derivative (w : Law) (n : ℕ) (t : ℝ) (ht : 0 < t) :
    HasDerivAt (fun v : ℝ => moment (complementLaw v.toNNReal w) n)
      (moment (addedComplement t.toNNReal w) n-moment (complementLaw t.toNNReal w) n) t := by
  let b (j : ℕ) := warningPower w j-1
  let f (j : ℕ) (v : ℝ) := weight n j * Real.exp (v*b j)
  let f' (j : ℕ) := weight n j*(Real.exp (t*b j)*b j)
  have hj (j : ℕ) : HasDerivAt (f j) (f' j) t := by
    have h := ((((hasDerivAt_id t).mul_const (b j)).exp).const_mul (weight n j))
    simpa only [one_mul,id_eq,f,f'] using h
  have h := HasDerivAt.fun_sum (u := Finset.range (n+1)) (fun j _ => hj j)
  rw [added_polynomial,base_polynomial,← Finset.sum_sub_distrib,Real.coe_toNNReal _ ht.le]
  have val : (∑ j ∈ Finset.range (n+1), f' j) = ∑ j ∈ Finset.range (n+1),
      (weight n j*(Real.exp (t*b j)*warningPower w j)-weight n j*Real.exp (t*b j)) := by
    apply Finset.sum_congr rfl
    intro j _
    change weight n j*(Real.exp (t*(warningPower w j-1))*(warningPower w j-1)) = weight n j*(Real.exp (t*(warningPower w j-1))*warningPower w j)-weight n j*Real.exp (t*(warningPower w j-1))
    ring
  rw [← val]
  apply h.congr_of_eventuallyEq
  filter_upwards [lt_mem_nhds ht] with v hv
  rw [base_polynomial,Real.coe_toNNReal _ hv.le]


def poissonSite (rate : ℝ≥0) (w : Law) : ℝ :=
  ∫ ab : Factor × Factor, siteCost ab.1 ab.2 ∂(signLaw rate w : Measure Factor).prod (signLaw rate w)

/-- Site cost with one additional independent warning on one of the signs. -/
def addedSite (rate : ℝ≥0) (w : Law) : ℝ :=
  ∫ ab : Message × Message, logCost (scaled ab.1 ab.2)
    ∂(complementLaw rate w : Measure Message).prod (addedComplement rate w)

set_option maxHeartbeats 1600000 in
/-- The single-warning differentiation rule for the two Poisson fields,
derived by differentiating their nonnegative site expansion. -/
theorem poisson_site_derivative (w : Law) (hi : finiteInverse w) (t : ℝ) (ht : 0 < t) :
    HasDerivAt (fun v : ℝ => poissonSite v.toNNReal w)
      (2*(addedSite t.toNNReal w-poissonSite t.toNNReal w)) t := by
  let b (v : ℝ) (j : ℕ) := moment (complementLaw v.toNNReal w) (j+1)
  let c (v : ℝ) (j : ℕ) := moment (addedComplement v.toNNReal w) (j+1)
  let d (j : ℕ) : ℝ := (j+1:ℕ)
  let f (j : ℕ) (v : ℝ) := (b v j)^2/d j
  let f' (j : ℕ) (v : ℝ) := 2*b v j*(c v j-b v j)/d j
  let B := t+1
  let C := Real.exp (B*|inverseMoment w-1|)
  have hj (j : ℕ) (v : ℝ) (hv : v ∈ Ioo 0 B) : HasDerivAt (f j) (f' j v) v := by
    have h := ((complement_moment_derivative w (j+1) v hv.1).pow 2).div_const (d j)
    simpa only [f,f',b,c,Nat.cast_ofNat,Nat.reduceSub,pow_one] using h
  have hs : Summable (fun j => 2*C*(1/d j^2)) := by
    apply Summable.mul_left
    exact (summable_nat_add_iff 1).mpr (Real.summable_one_div_nat_pow.mpr (by norm_num : 1 < 2))
  have one (x : Law) (j : ℕ) : moment x j ≤ 1 := by
    apply (moment_antitone x (Nat.zero_le j)).trans
    simp [moment]
  have maj (j : ℕ) (v : ℝ) (hv : v ∈ Ioo 0 B) : ‖f' j v‖ ≤ 2*C*(1/d j^2) := by
    have hc := complement_inverse v.toNNReal w hi
    have hd : 0 < d j := by dsimp [d]; positivity
    have bp : 0 ≤ b v j := moment_nonneg _ _
    have cap : b v j ≤ C/d j := by
      apply (le_div_iff₀ hd).mpr
      rw [mul_comm]
      apply (order_mul_moment_le_inverse _ hc.1 (j+1)).trans
      rw [hc.2,Real.coe_toNNReal _ hv.1.le]
      exact Real.exp_le_exp.mpr ((mul_le_mul_of_nonneg_left (le_abs_self _) hv.1.le).trans (mul_le_mul_of_nonneg_right hv.2.le (abs_nonneg _)))
    have diff : |c v j-b v j| ≤ 1 := by
      apply abs_le.mpr
      have cc : 0 ≤ c v j := moment_nonneg _ _
      have b₁ : b v j ≤ 1 := one _ _
      have c₁ : c v j ≤ 1 := one _ _
      constructor <;> linarith
    change ‖2*b v j*(c v j-b v j)/d j‖ ≤ _
    rw [Real.norm_eq_abs,abs_div,abs_mul,abs_of_nonneg (mul_nonneg (by norm_num) bp),abs_of_pos hd]
    calc (2*b v j)*|c v j-b v j|/d j ≤ (2*(C/d j))/d j := by
           apply div_le_div_of_nonneg_right _ hd.le
           exact (mul_le_of_le_one_right (mul_nonneg (by norm_num) bp) diff).trans (mul_le_mul_of_nonneg_left cap (by norm_num))
         _ = _ := by ring
  have atT : t ∈ Ioo 0 B := ⟨ht, by dsimp [B]; linarith⟩
  have value (v : ℝ) : HasSum (fun j => f j v) (poissonSite v.toNNReal w) := site_series _ w hi
  have h := hasDerivAt_tsum_of_isPreconnected hs isOpen_Ioo isPreconnected_Ioo hj maj atT (value t).summable atT
  have mix := mixed_log_series (complementLaw t.toNNReal w) (addedComplement t.toNNReal w) (complement_inverse t.toNNReal w hi).1
  have total : HasSum (fun j => f' j t) (2*(addedSite t.toNNReal w-poissonSite t.toNNReal w)) := by
    convert (mix.sub (value t)).mul_left 2 using 1
    funext j
    change 2*b t j*(c t j-b t j)/d j = 2*(b t j*c t j/d j-(b t j)^2/d j)
    ring
  rw [← total.tsum_eq]
  exact h.congr_of_eventuallyEq (Filter.Eventually.of_forall fun v => (value v).tsum_eq.symm)

end SurveyPropagation
