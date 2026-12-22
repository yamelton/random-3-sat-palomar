module
public import OAI.Probability.DilutedSpin.PoissonCompat
public import Mathlib.Analysis.Complex.ExponentialBounds
public import SPAnalysis.Score
import all SPAnalysis.Score
public import SPAnalysis.Common
import all SPAnalysis.Common
public import Mathlib.Analysis.SpecialFunctions.Trigonometric.Deriv
@[expose] public section


noncomputable section

open MeasureTheory ProbabilityTheory Set
open scoped BigOperators ENNReal NNReal

namespace SurveyPropagation.PointTrial

/-- The deterministic mark obtained by multiplying copies of the ordinary initial survey. -/
def halfProduct (n : ℕ) (hn : 0 < n) : Message :=
  ⟨Common.p n, pow_nonneg (by norm_num) _, pow_lt_one₀ (by norm_num) (by norm_num) hn.ne'⟩

private theorem iid_dirac (n : ℕ) (r : Message) :
    (iid n (diracProba r) : Measure (Fin n → Message)) =
      Measure.dirac (fun _ : Fin n => r) := by
  change Measure.pi (fun _ : Fin n => Measure.dirac r) = _
  apply Measure.pi_eq
  intro s hs
  classical
  by_cases h : ∀ i, r ∈ s i
  · rw [Measure.dirac_apply_of_mem (by simpa [mem_univ_pi] using h)]
    simp [Measure.dirac_apply_of_mem, h]
  · obtain ⟨j,hj⟩ := not_forall.mp h
    rw [Measure.dirac_apply,indicator_of_notMem (by simpa [mem_univ_pi] using h)]
    symm
    exact Finset.prod_eq_zero (Finset.mem_univ j) (by simp [Measure.dirac_apply,hj])

/-- At the ordinary point mass, every product appearing in a clause is deterministic. -/
theorem product_initial (n : ℕ) (hn : 0 < n) :
    (productLaw n hn initial : Measure Message) = Measure.dirac (halfProduct n hn) := by
  change Measure.map (leafProduct hn) (iid n (diracProba half) : Measure _) = _
  rw [iid_dirac,Measure.map_dirac' (measurable_leafProduct hn)]
  congr 1
  apply Subtype.ext
  simp [leafProduct,half,halfProduct,Common.p]

def factor (u : Message) (n : ℕ) : Factor :=
  ⟨(1-(u:ℝ))^n, pow_pos (sub_pos.mpr u.2.2) _, pow_le_one₀
    (sub_pos.mpr u.2.2).le (sub_le_self _ u.2.1)⟩

theorem sign_dirac (rate : ℝ≥0) (w : Message) :
    (signLaw rate (diracProba w) : Measure Factor) =
      (poissonMeasure rate).map (factor w) := by
  have cond (n : ℕ) : (conditionalSign (diracProba w) n : Measure Factor) =
      Measure.dirac (factor w n) := by
    change Measure.map (@signProduct n) (iid n (diracProba w) : Measure (Fin n → Message)) = _
    rw [iid_dirac,Measure.map_dirac' (measurable_signProduct n)]
    congr 1
    apply Subtype.ext
    simp [signProduct,factor]
  change (poissonMeasure rate).bind (fun n => (conditionalSign (diracProba w) n : Measure Factor)) = _
  simp_rw [cond]
  exact Measure.bind_dirac_eq_map _ Measurable.of_discrete

/-- Exact Poisson count representation of the two sign factors for the point trial. -/
theorem fields_initial (k : ℕ) (hk : 2 < k) (α : ℝ≥0) :
    let w := halfProduct (k-1) (by omega)
    let μ := poissonMeasure (countRate k α)
    (fields k hk α initial : Measure (Factor × Factor)) =
      (μ.prod μ).map (Prod.map (factor w) (factor w)) := by
  dsimp only
  have e : productLaw (k-1) (by omega) initial = diracProba (halfProduct (k-1) (by omega)) := by
    apply Subtype.ext
    exact product_initial _ _
  simp only [fields,ProbabilityMeasure.toMeasure_prod,e,sign_dirac]
  exact Measure.map_prod_map _ _ Measurable.of_discrete Measurable.of_discrete

/-- At the point trial, the clause cost is exactly `-log(1-2^(-k))`.
The only randomness left in its true score is a pair of independent Poisson counts. -/
theorem score_counts (k : ℕ) (hk : 2 < k) (α : ℝ≥0) :
    let μ := poissonMeasure (countRate k α)
    let w := halfProduct (k-1) (by omega)
    score k hk α initial =
      (∫ d : ℕ × ℕ, siteCost (factor w d.1) (factor w d.2) ∂μ.prod μ)
      + (k-1 : ℕ)*(α:ℝ)*Real.log (1-Common.p k) := by
  dsimp only
  rw [score,fields_initial,product_initial]
  rw [integral_map (Measurable.of_discrete.prodMap Measurable.of_discrete).aemeasurable
    (show Measurable (fun a : Factor × Factor => -Real.log (normalizer a.1 a.2)) by unfold normalizer; fun_prop).aestronglyMeasurable]
  simp [logCost,halfProduct,siteCost]


private theorem poisson_integral_of_hasSum (rate : ℝ≥0) (f : ℕ → ℝ) (hf : ∀ n, 0 ≤ f n)
    (v : ℝ) (h : HasSum (fun n => poissonPMFReal rate n * f n) v) :
    Integrable f (poissonMeasure rate) ∧ (∫ n, f n ∂poissonMeasure rate) = v := by
  have hnon (n : ℕ) : 0 ≤ poissonPMFReal rate n * f n := mul_nonneg poissonPMFReal_nonneg (hf n)
  have mass (n : ℕ) : poissonMeasure rate {n} = ENNReal.ofReal (poissonPMFReal rate n) :=
    poissonMeasure_singleton rate n
  have val : (∫⁻ n, ENNReal.ofReal (f n) ∂poissonMeasure rate) = ENNReal.ofReal v := by
    rw [lintegral_countable',← h.tsum_eq, ENNReal.ofReal_tsum_of_nonneg hnon h.summable]
    exact tsum_congr fun n => by rw [mass,ENNReal.ofReal_mul poissonPMFReal_nonneg,mul_comm]
  have hi : Integrable f (poissonMeasure rate) :=
    ⟨Measurable.of_discrete.aestronglyMeasurable,
      (hasFiniteIntegral_iff_ofReal (ae_of_all _ hf)).2 (val ▸ ENNReal.ofReal_lt_top)⟩
  refine ⟨hi,?_⟩
  rw [← ofReal_integral_eq_lintegral_ofReal hi (ae_of_all _ hf)] at val
  exact (ENNReal.ofReal_eq_ofReal_iff (integral_nonneg hf) (h.nonneg hnon)).mp val

private theorem poisson_exp (rate : ℝ≥0) (a : ℝ) :
    (∫ n : ℕ, Real.exp (a*n) ∂poissonMeasure rate) =
      Real.exp ((rate:ℝ)*(Real.exp a-1)) := by
  have h := (poisson_integral_of_hasSum rate (fun n => Real.exp a ^ n)
    (fun _ => pow_nonneg (Real.exp_pos _).le _) _ (poisson_tilt rate (Real.exp a))).2
  simpa only [←Real.exp_nat_mul,mul_comm a] using h

/-- The exact tilted moment-generating function for X=h(D₁-D₀) and
Y=exp(-h(D₀+D₁)), valid at every real tilt. -/
theorem tilted_transform (rate : ℝ≥0) (h j s : ℝ) :
    let μ := poissonMeasure rate
    (∫ d : ℕ × ℕ, Real.exp (-j*h*(d.1+d.2 : ℝ) + s*h*((d.2:ℝ)-d.1)) ∂μ.prod μ) =
      Real.exp (2*(rate:ℝ)*(Real.exp (-j*h)*Real.cosh (s*h)-1)) := by
  dsimp only
  have f (d : ℕ × ℕ) : Real.exp (-j*h*(d.1+d.2 : ℝ) + s*h*((d.2:ℝ)-d.1)) =
      Real.exp ((-j*h-s*h)*d.1)*Real.exp ((-j*h+s*h)*d.2) := by
    rw [←Real.exp_add]; congr 1; ring
  simp_rw [f]
  rw [integral_prod_mul (fun d : ℕ => Real.exp ((-j*h-s*h)*d))
      (fun d : ℕ => Real.exp ((-j*h+s*h)*d)),poisson_exp,poisson_exp,←Real.exp_add]
  congr 1
  rw [sub_eq_add_neg (-j*h),Real.exp_add,Real.exp_add,Real.cosh_eq]
  ring


private theorem poisson_count (rate : ℝ≥0) :
    Integrable (fun n : ℕ => (n:ℝ)) (poissonMeasure rate) ∧
      (∫ n : ℕ, (n:ℝ) ∂poissonMeasure rate) = rate := by
  have recurrence (n : ℕ) : poissonPMFReal rate (n+1) * ((n+1:ℕ):ℝ) = rate * poissonPMFReal rate n := by
    simp only [poissonPMFReal, Nat.factorial_succ,Nat.cast_mul,pow_succ]
    field_simp
  apply poisson_integral_of_hasSum rate _ (fun _ => Nat.cast_nonneg _) _
  apply (hasSum_nat_add_iff' 1).mp
  simp only [Finset.sum_range_one,Nat.cast_zero,mul_zero,sub_zero,recurrence]
  simpa only [mul_one] using (poissonPMFRealSum rate).mul_left (rate:ℝ)

def logHalf (u : Message) := -Real.log (1-(u:ℝ)) / 2
def imbalance (h : ℝ) (d : ℕ × ℕ) := h*((d.2:ℝ)-d.1)
def attenuation (h : ℝ) (d : ℕ × ℕ) := Real.exp (-h*((d.1:ℝ)+d.2))
def freeCorrection (h : ℝ) (d : ℕ × ℕ) := attenuation h d / (2*Real.cosh (imbalance h d))

theorem logHalf_nonneg (u : Message) : 0 ≤ logHalf u := by
  apply div_nonneg _ (by norm_num)
  exact neg_nonneg.mpr (Real.log_nonpos (sub_pos.mpr u.2.2).le (sub_le_self _ u.2.1))

private theorem factor_exp (u : Message) (d : ℕ) :
    (factor u d : ℝ) = Real.exp (-2*logHalf u*d) := by
  rw [show -2*logHalf u*d = (d:ℝ)*Real.log (1-(u:ℝ)) by unfold logHalf; ring,
    Real.exp_nat_mul,Real.exp_log (sub_pos.mpr u.2.2)]
  rfl

theorem correction_bounds (h : ℝ) (hh : 0 ≤ h) (d : ℕ × ℕ) :
    0 < freeCorrection h d ∧ freeCorrection h d ≤ 1/2 := by
  have pos := Real.cosh_pos (imbalance h d)
  have unit := Real.one_le_cosh (imbalance h d)
  have small : attenuation h d ≤ 1 := Real.exp_le_one_iff.mpr (by
    exact mul_nonpos_of_nonpos_of_nonneg (neg_nonpos.mpr hh) (by positivity))
  constructor
  · exact div_pos (Real.exp_pos _) (by positivity)
  · apply (div_le_iff₀ (by positivity : 0 < 2*Real.cosh (imbalance h d))).2
    linarith

/-- The exact decomposition of the site term in the two independent clause counts. -/
theorem site_point (w : Message) (d : ℕ × ℕ) :
    let h := logHalf w
    siteCost (factor w d.1) (factor w d.2) =
      -Real.log 2+h*((d.1:ℝ)+d.2)-Real.log (Real.cosh (imbalance h d))-
        Real.log (1-freeCorrection h d) := by
  let h := logHalf w
  have hy : 0 < attenuation h d := Real.exp_pos _
  have hc := Real.cosh_pos (imbalance h d)
  have hb := correction_bounds h (logHalf_nonneg _) d
  have hf : 0 < 1-freeCorrection h d := by linarith
  have sumFactors : 2*attenuation h d*Real.cosh (imbalance h d) =
      (factor w d.1:ℝ)+(factor w d.2:ℝ) := by
    rw [Real.cosh_eq,factor_exp,factor_exp]
    dsimp [imbalance,attenuation]
    rw [show ∀ a b c : ℝ, 2*a*((b+c)/2)=a*b+a*c by intros; ring]
    rw [←Real.exp_add,←Real.exp_add]
    congr 2 <;> ring
  have productFactors : (factor w d.1:ℝ)*(factor w d.2:ℝ) = attenuation h d ^ 2 := by
    unfold attenuation
    rw [factor_exp,factor_exp,←Real.exp_add,pow_two,←Real.exp_add]
    congr 1
    ring
  have normEq : normalizer (factor w d.1) (factor w d.2) =
       (2*attenuation h d*Real.cosh (imbalance h d))*(1-freeCorrection h d) := by
    unfold normalizer
    rw [←sumFactors,productFactors]
    unfold freeCorrection
    field_simp
  change -Real.log (normalizer (factor w d.1) (factor w d.2)) = _
  rw [normEq,Real.log_mul (by positivity) hf.ne',Real.log_mul (by positivity) hc.ne',
    Real.log_mul (by norm_num) hy.ne',show Real.log (attenuation h d) = -h*((d.1:ℝ)+d.2) from Real.log_exp _]
  ring


private theorem norm_log_cosh_le (x : ℝ) :
    ‖Real.log (Real.cosh x)‖ ≤ |x| := by
  rw [Real.norm_eq_abs,abs_of_nonneg (Real.log_nonneg (Real.one_le_cosh x))]
  apply (Real.log_le_iff_le_exp (Real.cosh_pos _)).2
  rw [Real.cosh_eq]
  linarith [Real.exp_le_exp.mpr (le_abs_self x),Real.exp_le_exp.mpr (neg_le_abs x)]

private theorem correction_integrable (rate : ℝ≥0) (h : ℝ) (hh : 0 ≤ h) :
    let μ := poissonMeasure rate
    Integrable (fun d : ℕ × ℕ => Real.log (1-freeCorrection h d)) (μ.prod μ) := by
  apply (integrable_const (μ := (poissonMeasure rate).prod (poissonMeasure rate)) (1:ℝ)).mono'
    (Measurable.of_discrete.aestronglyMeasurable)
  apply ae_of_all
  intro d
  have hb := correction_bounds h hh d
  have lo : (1:ℝ)/2 ≤ 1-freeCorrection h d := by linarith
  have pos : 0 < 1-freeCorrection h d := by linarith
  rw [Real.norm_eq_abs,abs_of_nonpos (Real.log_nonpos pos.le (by linarith))]
  have val := Real.log_le_log (by norm_num : (0:ℝ)<1/2) lo
  rw [one_div,Real.log_inv] at val
  linarith [Real.log_le_sub_one_of_pos (by norm_num : (0:ℝ)<2)]

private theorem minus_h_add_log_cosh (w : Message) :
    -logHalf w + Real.log (Real.cosh (logHalf w)) = Real.log (1-(w:ℝ)/2) := by
  let h := logHalf w
  have safe := sub_pos.mpr w.2.2
  have rightpos : 0 < 1-(w:ℝ)/2 := by linarith
  apply Real.exp_injective
  rw [Real.exp_add,Real.exp_log (Real.cosh_pos _),Real.exp_log rightpos,Real.cosh_eq,mul_div_assoc']
  have split : -(logHalf w) + -(logHalf w) = Real.log (1-(w:ℝ)) := by
    unfold logHalf
    ring
  rw [mul_add,←Real.exp_add,neg_add_cancel,Real.exp_zero,←Real.exp_add,split,Real.exp_log safe]
  ring

/-- Appendix B.2's exact identity for the genuine point-trial score, prior
to the quantitative Taylor and tail bounds. -/
theorem score_identity (k : ℕ) (hk : 2 < k) (α : ℝ≥0) :
    let h := logHalf (halfProduct (k-1) (by omega))
    let μ := poissonMeasure (countRate k α);
    -score k hk α initial =
      Real.log 2 + (α:ℝ)*Real.log (1-Common.p k) +
        ((∫ d, Real.log (Real.cosh (imbalance h d)) ∂μ.prod μ) -
          ((k:ℝ)*α)*Real.log (Real.cosh h)) +
        (∫ d, Real.log (1-freeCorrection h d) ∂μ.prod μ) := by
  let w := halfProduct (k-1) (by omega)
  let h := logHalf w
  let rate := countRate k α
  let μ := poissonMeasure rate
  let total (d : ℕ × ℕ) := h*((d.1:ℝ)+d.2)
  have hi := (poisson_count rate).1
  have hh := logHalf_nonneg w
  have htotal : Integrable total (μ.prod μ) := ((hi.comp_fst μ).add (hi.comp_snd μ)).const_mul h
  have hc : Integrable (fun d : ℕ × ℕ => Real.log (Real.cosh (imbalance h d))) (μ.prod μ) := by
    apply htotal.mono' Measurable.of_discrete.aestronglyMeasurable
    apply ae_of_all
    intro d
    apply (norm_log_cosh_le _).trans
    rw [imbalance,abs_mul,abs_of_nonneg hh]
    unfold total
    apply mul_le_mul_of_nonneg_left _ hh
    rw [abs_le]
    constructor <;> push_cast <;> linarith [Nat.cast_nonneg (α:=ℝ) d.1,Nat.cast_nonneg (α:=ℝ) d.2]
  have hw := correction_integrable rate h hh
  have ev : (∫ d : ℕ × ℕ, total d ∂μ.prod μ) = h*(rate+rate) := by
    unfold total
    rw [integral_const_mul,integral_add (hi.comp_fst μ) (hi.comp_snd μ),
      integral_fun_fst (fun n : ℕ => (n:ℝ)),integral_fun_snd (fun n : ℕ => (n:ℝ))]
    simp [μ,(poisson_count rate).2]
  have point := score_counts k hk α
  dsimp only at point ⊢
  change score k hk α initial = (∫ d, siteCost (factor w d.1) (factor w d.2) ∂μ.prod μ) + _ at point
  simp_rw [site_point] at point
  change score k hk α initial = (∫ d : ℕ × ℕ, ((-Real.log 2 + total d) -
    Real.log (Real.cosh (imbalance h d)))-Real.log (1-freeCorrection h d) ∂μ.prod μ) + _ at point
  have base : Integrable (fun d : ℕ × ℕ => -Real.log 2 + total d) (μ.prod μ) :=
    (integrable_const (-Real.log 2)).add htotal
  have nextTerm : Integrable (fun d : ℕ × ℕ => -Real.log 2 + total d -
      Real.log (Real.cosh (imbalance h d))) (μ.prod μ) := base.sub hc
  rw [integral_sub nextTerm hw,integral_sub base hc,
    integral_add (integrable_const (-Real.log 2)) htotal,integral_const,ev] at point
  simp only [probReal_univ,one_smul] at point
  have prod : (w:ℝ)/2 = Common.p k := by
    change Common.p (k-1)/2=Common.p k
    conv_rhs => rw [show k=k-1+1 by omega,Common.p,pow_succ]
    unfold Common.p
    ring
  have e := minus_h_add_log_cosh w
  rw [prod] at e
  change -h+Real.log (Real.cosh h)=_ at e
  change -score k hk α initial = Real.log 2 + (α:ℝ)*Real.log (1-Common.p k) +
      ((∫ d, Real.log (Real.cosh (imbalance h d)) ∂μ.prod μ)-
        ((k:ℝ)*α)*Real.log (Real.cosh h)) +
      (∫ d, Real.log (1-freeCorrection h d) ∂μ.prod μ)
  rw [point,←e]
  push_cast [Nat.cast_sub (show 1 ≤ k by omega)]
  change _ = _
  have v : (rate:ℝ) = (k:ℝ)*(α:ℝ)/2 := by simp [rate,countRate]
  rw [v]
  ring

/-- Falling factorial polynomials used to evaluate tilted discrete moments. -/
private def falling : ℕ → ℝ → ℝ
  | 0, _ => 1
  | j+1, z => z*falling j (z-1)

private theorem falling_nonneg (j n : ℕ) : 0 ≤ falling j n := by
  induction j generalizing n with
  | zero => simp [falling]
  | succ j ih =>
    cases n with
    | zero => simp [falling]
    | succ n => simpa [falling] using mul_nonneg (by positivity : 0 ≤ (n:ℝ)+1) (ih n)

private theorem falling_hasSum (rate : ℝ≥0) (a : ℝ) (j : ℕ) :
    HasSum (fun n : ℕ => poissonPMFReal rate n*(a^n*falling j n))
      (((rate:ℝ)*a)^j * Real.exp ((rate:ℝ)*(a-1))) := by
  induction j with
  | zero => simpa [falling] using poisson_tilt rate a
  | succ j ih =>
    have pmf (n : ℕ) : poissonPMFReal rate (n+1) * ((n:ℝ)+1) = rate*poissonPMFReal rate n := by
      simp only [poissonPMFReal,Nat.factorial_succ,Nat.cast_mul,Nat.cast_add_one,pow_succ]
      field_simp
    have step (n : ℕ) : poissonPMFReal rate (n+1)*(a^(n+1)*falling (j+1) (n+1:ℕ)) =
        ((rate:ℝ)*a)*(poissonPMFReal rate n*(a^n*falling j n)) := by
      simp only [Nat.cast_add_one,falling,add_sub_cancel_right,pow_succ]
      linear_combination (a^n*a*falling j n)*pmf n
    apply (hasSum_nat_add_iff' 1).mp
    have z : poissonPMFReal rate 0*(a^0*falling (j+1) 0)=0 := by simp [falling]
    simp only [Finset.sum_range_one,Nat.cast_zero,z,sub_zero]
    convert! ih.mul_left ((rate:ℝ)*a) using 1
    · funext n; exact step n
    · rw [pow_succ]; ring

private def weightedFalling (a : ℝ) (j n : ℕ) : ℝ := a^n*falling j n

private theorem falling_integral (rate : ℝ≥0) {a : ℝ} (ha : 0 ≤ a) (j : ℕ) :
    Integrable (weightedFalling a j) (poissonMeasure rate) ∧
    (∫ n, weightedFalling a j n ∂poissonMeasure rate) =
      (((rate:ℝ)*a)^j * Real.exp ((rate:ℝ)*(a-1))) :=
  poisson_integral_of_hasSum rate _ (fun n => mul_nonneg (pow_nonneg ha _) (falling_nonneg j n)) _ (falling_hasSum _ _ _)

/-- Each triple represents an integer coefficient and the two falling-factorial
degrees. Applying a list of terms as a polynomial allows the same short
integration argument for second, fourth and sixth moments. -/
private abbrev Term := ℤ × ℕ × ℕ

private def coeffs : List Term → ℝ → ℝ → ℝ
  | [], _, _ => 0
  | (c,u,v)::ts, x, y => (c:ℝ)*falling u x*falling v y+coeffs ts x y

private def tiltEval : List Term → ℝ → ℝ
  | [], _ => 0
  | (c,u,v)::ts, z => (c:ℝ)*z^u*z^v+tiltEval ts z

private def weightedPoly (a : ℝ) (ts : List Term) (d : ℕ × ℕ) :=
  a^d.1*a^d.2*coeffs ts d.1 d.2

private theorem poly_integral (rate : ℝ≥0) {a : ℝ} (ha : 0 ≤ a) (ts : List Term) :
    let μ := poissonMeasure rate
    Integrable (weightedPoly a ts) (μ.prod μ) ∧
      (∫ d, weightedPoly a ts d ∂μ.prod μ) =
        Real.exp ((rate:ℝ)*(a-1))^2*tiltEval ts ((rate:ℝ)*a) := by
  dsimp only
  induction ts with
  | nil =>
    have zero : weightedPoly a [] = fun _ => 0 := by funext d; simp [weightedPoly,coeffs]
    simp [zero,tiltEval]
  | cons t ts ih =>
    rcases t with ⟨c,u,v⟩
    let fu := weightedFalling a u
    let fv := weightedFalling a v
    have eqn : weightedPoly a ((c,u,v)::ts) = fun d : ℕ × ℕ =>
        (c:ℝ)*(fu d.1*fv d.2)+weightedPoly a ts d := by
      funext d
      simp only [weightedPoly,coeffs,fu,fv,weightedFalling]
      ring
    rw [eqn]
    have hu := falling_integral rate ha u
    have hv := falling_integral rate ha v
    have hi := (hu.1.mul_prod hv.1).const_mul (c:ℝ)
    refine ⟨hi.add ih.1,?_⟩
    rw [integral_add hi ih.1,integral_const_mul,integral_prod_mul fu fv,ih.2]
    dsimp only [fu,fv]
    rw [hu.2,hv.2]
    simp only [tiltEval]
    ring


/-- Exponentially weighted powers of the difference between independent
Poisson counts. The parameter a multiplies the weight of each count. -/
def weightedMoment (rate : ℝ≥0) (a : ℝ) (n : ℕ) : ℝ :=
  let μ := poissonMeasure rate
  ∫ d : ℕ × ℕ, a^d.1*a^d.2*((d.2:ℝ)-d.1)^n ∂μ.prod μ

private def degree2 : List Term :=
  [(1,0,1),(1,0,2),(1,1,0),(-2,1,1),(1,2,0)]

theorem weightedMoment_2 (rate : ℝ≥0) {a : ℝ} (ha : 0 ≤ a) :
    let v := 2*(rate:ℝ)*a
    weightedMoment rate a 2 = Real.exp (2*(rate:ℝ)*(a-1))*(v) := by
  dsimp only
  have expansion (x y : ℝ) : (y-x)^2=coeffs degree2 x y := by
    norm_num [degree2,coeffs,falling] <;> ring
  unfold weightedMoment
  simp_rw [expansion]
  change (∫ d, weightedPoly a degree2 d ∂(poissonMeasure rate).prod (poissonMeasure rate)) = _
  rw [(poly_integral rate ha degree2).2, pow_two, ←Real.exp_add]
  rw [show (rate:ℝ)*(a-1)+rate*(a-1)=2*rate*(a-1) by ring]
  simp only [degree2,tiltEval]
  push_cast
  ring

private def degree4 : List Term :=
  [(1,0,1),(7,0,2),(6,0,3),(1,0,4),(1,1,0),
     (-2,1,1),(-6,1,2),(-4,1,3),(7,2,0),(-6,2,1),
     (6,2,2),(6,3,0),(-4,3,1),(1,4,0)]

theorem weightedMoment_4 (rate : ℝ≥0) {a : ℝ} (ha : 0 ≤ a) :
    let v := 2*(rate:ℝ)*a
    weightedMoment rate a 4 = Real.exp (2*(rate:ℝ)*(a-1))*(v+3*v^2) := by
  dsimp only
  have expansion (x y : ℝ) : (y-x)^4=coeffs degree4 x y := by
    norm_num [degree4,coeffs,falling] <;> ring
  unfold weightedMoment
  simp_rw [expansion]
  change (∫ d, weightedPoly a degree4 d ∂(poissonMeasure rate).prod (poissonMeasure rate)) = _
  rw [(poly_integral rate ha degree4).2, pow_two, ←Real.exp_add]
  rw [show (rate:ℝ)*(a-1)+rate*(a-1)=2*rate*(a-1) by ring]
  simp only [degree4,tiltEval]
  push_cast
  ring

private def degree6 : List Term :=
  [(1,0,1),(31,0,2),(90,0,3),(65,0,4),(15,0,5),
     (1,0,6),(1,1,0),(-2,1,1),(-30,1,2),(-80,1,3),
     (-45,1,4),(-6,1,5),(31,2,0),(-30,2,1),(30,2,2),
     (30,2,3),(15,2,4),(90,3,0),(-80,3,1),(30,3,2),
     (-20,3,3),(65,4,0),(-45,4,1),(15,4,2),(15,5,0),
     (-6,5,1),(1,6,0)]

theorem weightedMoment_6 (rate : ℝ≥0) {a : ℝ} (ha : 0 ≤ a) :
    let v := 2*(rate:ℝ)*a
    weightedMoment rate a 6 = Real.exp (2*(rate:ℝ)*(a-1))*(v+15*v^2+15*v^3) := by
  dsimp only
  have expansion (x y : ℝ) : (y-x)^6=coeffs degree6 x y := by
    norm_num [degree6,coeffs,falling] <;> ring
  unfold weightedMoment
  simp_rw [expansion]
  change (∫ d, weightedPoly a degree6 d ∂(poissonMeasure rate).prod (poissonMeasure rate)) = _
  rw [(poly_integral rate ha degree6).2, pow_two, ←Real.exp_add]
  rw [show (rate:ℝ)*(a-1)+rate*(a-1)=2*rate*(a-1) by ring]
  simp only [degree6,tiltEval]
  push_cast
  ring

private theorem from_derivative {f g : ℝ → ℝ} (df : ∀ x, HasDerivAt f (g x) x)
    (dg : ∀ x, 0 ≤ x → 0 ≤ g x) {x : ℝ} (hx : 0 ≤ x) :
    f 0 ≤ f x := by
  have mono := monotoneOn_of_hasDerivWithinAt_nonneg (D := Ici (0:ℝ)) (f := f) (f' := g)
    (convex_Ici _) ((continuous_iff_continuousAt.mpr (fun t => (df t).continuousAt)).continuousOn)
    (fun t _ => (df t).hasDerivWithinAt) (fun t ht => dg t (interior_subset ht))
  exact mono (by simp : (0:ℝ) ∈ Ici (0:ℝ)) (mem_Ici.mpr hx) hx

private theorem dtanh (x : ℝ) : HasDerivAt Real.tanh (1-Real.tanh x^2) x := by
  have d := (Real.hasDerivAt_sinh x).div (Real.hasDerivAt_cosh x) (Real.cosh_pos x).ne'
  convert! d using 1
  · funext t; exact Real.tanh_eq_sinh_div_cosh t
  · rw [Real.tanh_eq_sinh_div_cosh]
    field_simp

private theorem dlogcosh (x : ℝ) :
    HasDerivAt (fun z => Real.log (Real.cosh z)) (Real.tanh x) x := by
  simpa [Real.tanh_eq_sinh_div_cosh] using (Real.hasDerivAt_cosh x).log (Real.cosh_pos x).ne'

private theorem tanh_bounds {x : ℝ} (hx : 0 ≤ x) :
    0 ≤ Real.tanh x ∧ Real.tanh x ≤ x ∧ x-x^3/3 ≤ Real.tanh x := by
  have pos (t : ℝ) (ht : 0 ≤ t) : 0 ≤ Real.tanh t := by
    rw [Real.tanh_eq_sinh_div_cosh]
    apply div_nonneg _ (Real.cosh_pos _).le
    simpa using Real.sinh_le_sinh.mpr ht
  have top (t : ℝ) (ht : 0 ≤ t) : Real.tanh t ≤ t := by
    have h := from_derivative (f := fun z => z-Real.tanh z)
      (g := fun z => 1-(1-Real.tanh z^2)) (fun z => (hasDerivAt_id z).sub (dtanh z))
      (fun z _ => by nlinarith [sq_nonneg (Real.tanh z)]) ht
    simpa using h
  have tder (z : ℝ) : HasDerivAt (fun v : ℝ => Real.tanh v-v+v^3/3)
      (z^2-Real.tanh z^2) z := by
    convert! ((dtanh z).sub (hasDerivAt_id z)).add (((hasDerivAt_id z).pow 3).div_const (3:ℝ)) using 1 <;> norm_num <;> ring
  have h := from_derivative tder (fun z hz => sub_nonneg.mpr (pow_le_pow_left₀ (pos z hz) (top z hz) 2)) hx
  simp only [Real.tanh_zero,sub_zero,zero_pow (by decide : 3 ≠ 0),zero_div,zero_add] at h
  exact ⟨pos _ hx,top _ hx,by linarith⟩

private theorem tanh_sq_lower {x : ℝ} (hx : 0 ≤ x) :
    x^2 - 2*x^4/3 ≤ Real.tanh x^2 := by
  obtain ⟨pos,ub,lb⟩ := tanh_bounds hx
  have u : x-Real.tanh x ≤ x^3/3 := by linarith
  have v : x+Real.tanh x ≤ 2*x := by linarith
  have p := mul_le_mul u v (by linarith) (by positivity)
  nlinarith only [p]

private theorem tanh_quintic {x : ℝ} (hx : 0 ≤ x) :
    Real.tanh x ≤ x-x^3/3+2*x^5/15 := by
  let f := fun z : ℝ => z-z^3/3+2*z^5/15-Real.tanh z
  have df (z : ℝ) : HasDerivAt f (Real.tanh z^2-z^2+2*z^4/3) z := by
    convert! ((((hasDerivAt_id z).sub (((hasDerivAt_id z).pow 3).div_const (3:ℝ))).add
      ((((hasDerivAt_id z).pow 5).const_mul (2:ℝ)).div_const (15:ℝ))).sub (dtanh z)) using 1 <;> norm_num <;> ring
  have h := from_derivative df (fun z hz => by linarith [tanh_sq_lower hz]) hx
  simpa [f] using h

/-- Uniform Taylor remainder for log cosh, on the entire real line. -/
theorem log_cosh_bounds (x : ℝ) :
    0 ≤ Real.log (Real.cosh x)-x^2/2+x^4/12 ∧
      Real.log (Real.cosh x)-x^2/2+x^4/12 ≤ x^6/45 := by
  have pos (t : ℝ) (ht : 0 ≤ t) :
      0 ≤ Real.log (Real.cosh t)-t^2/2+t^4/12 ∧
      Real.log (Real.cosh t)-t^2/2+t^4/12 ≤ t^6/45 := by
    let f := fun z : ℝ => Real.log (Real.cosh z)-z^2/2+z^4/12
    have df (z : ℝ) : HasDerivAt f (Real.tanh z-z+z^3/3) z := by
      convert! (((dlogcosh z).sub (((hasDerivAt_id z).pow 2).div_const (2:ℝ))).add
        (((hasDerivAt_id z).pow 4).div_const (12:ℝ))) using 1 <;> norm_num <;> ring
    have f0 : f 0 = 0 := by norm_num [f]
    have lo := from_derivative df (fun z hz => by linarith [(tanh_bounds hz).2.2]) ht
    rw [f0] at lo
    have dtop (z : ℝ) : HasDerivAt (fun u : ℝ => u^6/45-f u)
        (z-z^3/3+2*z^5/15-Real.tanh z) z := by
      convert! ((((hasDerivAt_id z).pow 6).div_const (45:ℝ)).sub (df z)) using 1 <;> norm_num <;> ring
    have hi := from_derivative dtop (fun z hz => sub_nonneg.mpr (tanh_quintic hz)) ht
    norm_num [f0] at hi
    exact ⟨lo,hi⟩
  obtain h | h := le_total 0 x
  · exact pos x h
  · simpa [show (-x)^4=x^4 by ring,show (-x)^6=x^6 by ring] using pos (-x) (neg_nonneg.mpr h)


private theorem dsech (x : ℝ) : HasDerivAt (fun z => (Real.cosh z)⁻¹)
    (-(Real.cosh x)⁻¹*Real.tanh x) x := by
  convert! (Real.hasDerivAt_cosh x).inv (Real.cosh_pos x).ne' using 1
  rw [Real.tanh_eq_sinh_div_cosh]
  field_simp

/-- A fourth-order global bound on the hyperbolic secant with constants
sufficient for the weighted correction. -/
theorem sech_bounds (x : ℝ) :
    0 ≤ (Real.cosh x)⁻¹-1+x^2/2 ∧ (Real.cosh x)⁻¹-1+x^2/2 ≤ 2*x^4 := by
  let f := fun z : ℝ => (Real.cosh z)⁻¹-1+z^2/2
  let derivF := fun z : ℝ => z-(Real.cosh z)⁻¹*Real.tanh z
  have df (z : ℝ) : HasDerivAt f (derivF z) z := by
    convert! ((dsech z).sub_const 1).add (((hasDerivAt_id z).pow 2).div_const (2:ℝ)) using 1 <;>
      dsimp [f, derivF] <;> ring
  have f0 : f 0 = 0 := by norm_num [f]
  have sinv (z : ℝ) : (Real.cosh z)⁻¹ ≤ 1 := inv_le_one_of_one_le₀ (Real.one_le_cosh z)
  have low (z : ℝ) (hz : 0 ≤ z) : 0 ≤ f z := by
    rw [← f0]
    apply from_derivative df _ hz
    intro v hv
    obtain ⟨tpos,tu,_⟩ := tanh_bounds hv
    dsimp [derivF]
    linarith [mul_le_mul_of_nonneg_right (sinv v) tpos]
  have top (z : ℝ) (hz : 0 ≤ z) : f z ≤ 2*z^4 := by
    have dt (v : ℝ) : HasDerivAt (fun y => 2*y^4-f y) (8*v^3-derivF v) v := by
      convert! ((((hasDerivAt_id v).pow 4).const_mul (2:ℝ)).sub (df v)) using 1 <;> norm_num <;> ring
    have h := from_derivative dt (fun v hv => by
      obtain ⟨tpos,tup,tdn⟩ := tanh_bounds hv
      have bound := low v hv
      change 0 ≤ (Real.cosh v)⁻¹-1+v^2/2 at bound
      have loss : 1-(Real.cosh v)⁻¹ ≤ v^2/2 := by linarith
      have rem := mul_le_mul loss tup tpos (div_nonneg (sq_nonneg _) (by norm_num))
      dsimp [derivF]
      nlinarith [pow_nonneg hv 3]) hz
    norm_num [f0] at h
    exact h
  obtain hx | hx := le_total 0 x
  · exact ⟨low x hx,top x hx⟩
  · have lo := low (-x) (neg_nonneg.mpr hx)
    have hi := top (-x) (neg_nonneg.mpr hx)
    simpa [f,show (-x)^4=x^4 by ring] using And.intro lo hi

/-- A general identity taking a tilted moment of the count difference
to the corresponding weighted moment of the physical imbalance. -/
theorem expected_imbalance_power (rate : ℝ≥0) (h j : ℝ) (q : ℕ) :
    let μ := poissonMeasure rate
    (∫ d : ℕ × ℕ, Real.exp (-j*h*((d.1:ℝ)+d.2))*(imbalance h d)^q ∂μ.prod μ) =
      h^q*weightedMoment rate (Real.exp (-j*h)) q := by
  dsimp only
  rw [weightedMoment,←integral_const_mul]
  apply integral_congr_ae
  apply ae_of_all
  intro d
  simp only [imbalance,mul_pow]
  rw [mul_add,Real.exp_add,mul_comm (-j*h) (d.1:ℝ),mul_comm (-j*h) (d.2:ℝ),
    Real.exp_nat_mul,Real.exp_nat_mul]
  ring

private theorem imbalance_integrable (rate : ℝ≥0) (h : ℝ) (q : ℕ) :
    let μ := poissonMeasure rate
    Integrable (fun d : ℕ × ℕ => (imbalance h d)^q) (μ.prod μ) := by
  let μ := poissonMeasure rate
  have base : Integrable (fun n : ℕ => (Real.exp 1)^n) μ :=
    (poisson_integral_of_hasSum rate _ (fun n => pow_nonneg (Real.exp_pos 1).le n) _
      (poisson_tilt rate (Real.exp 1))).1
  have dom := (base.mul_prod base).const_mul (|h|^q*(q.factorial:ℝ))
  apply dom.mono' Measurable.of_discrete.aestronglyMeasurable
  apply ae_of_all
  intro d
  rw [Real.norm_eq_abs,abs_pow,imbalance,abs_mul,mul_pow]
  have delta : |(d.2:ℝ)-d.1| ≤ (d.1:ℝ)+d.2 := by
    rw [abs_le]
    constructor <;> linarith [Nat.cast_nonneg (α:=ℝ) d.1,Nat.cast_nonneg (α:=ℝ) d.2]
  have exponent : Real.exp (↑d.1+↑d.2) = (Real.exp 1)^d.1*(Real.exp 1)^d.2 := by
    rw [Real.exp_add,←Real.exp_nat_mul,←Real.exp_nat_mul,mul_one,mul_one]
  have bound := (div_le_iff₀ (by positivity : (0:ℝ)<q.factorial)).mp
    (Real.pow_div_factorial_le_exp ((d.1:ℝ)+d.2) (by positivity) q)
  rw [exponent] at bound
  calc
    _ ≤ |h|^q*(((d.1:ℝ)+d.2)^q) := mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (abs_nonneg _) delta q) (by positivity)
    _ ≤ _ := by
      simpa only [mul_assoc,mul_left_comm,mul_comm] using mul_le_mul_of_nonneg_left bound (pow_nonneg (abs_nonneg h) q)

/-- One-sided remainder for any Taylor order of the logarithm. -/
theorem log_remainder {w : ℝ} (hw : 0 ≤ w) (hu : w < 1) (j : ℕ) :
    let s := ∑ i ∈ Finset.range j, w^(i+1)/((i:ℝ)+1)
    0 ≤ -Real.log (1-w)-s ∧
      -Real.log (1-w)-s ≤ w^(j+1)/(((j:ℝ)+1)*(1-w)) := by
  dsimp only
  have full := Real.hasSum_pow_div_log_of_abs_lt_one ((abs_of_nonneg hw).trans_lt hu)
  have tail := (hasSum_nat_add_iff' j).mpr full
  have term (n : ℕ) : w^(n+j+1)/((↑(n+j):ℝ)+1) ≤
      (w^(j+1)/((j:ℝ)+1))*w^n := by
    rw [show n+j+1=(j+1)+n by omega,pow_add,Nat.cast_add]
    have low := div_le_div_of_nonneg_left (mul_nonneg (pow_nonneg hw (j+1)) (pow_nonneg hw n))
      (by positivity : 0<(j:ℝ)+1) (show (j:ℝ)+1 ≤ n+j+1 by linarith [Nat.cast_nonneg (α:=ℝ) n])
    convert! low using 1 <;> ring
  have geo := (hasSum_geometric_of_lt_one hw hu).mul_left (w^(j+1)/((j:ℝ)+1))
  refine ⟨tail.nonneg (fun n => by positivity),?_⟩
  have le := hasSum_le term tail geo
  convert! le using 1
  simp [div_eq_mul_inv,mul_comm,mul_left_comm,mul_assoc]

/-- Error estimate for the nonlinear part of the point-mass site score.
All bounds hold for every real imbalance and every attenuation in [0,1]. -/
theorem point_correction_error (x y : ℝ) (hy : 0 ≤ y) (yu : y ≤ 1) :
    let w := y*(Real.cosh x)⁻¹/2
    |-Real.log (1-w)-(y/2-y*x^2/4+y^2/8)| ≤ y*x^4+y^2*x^2/8+y^3/12 := by
  let s := (Real.cosh x)⁻¹
  let w := y*s/2
  have spos : 0 ≤ s := (inv_pos.mpr (Real.cosh_pos x)).le
  have su : s ≤ 1 := inv_le_one_of_one_le₀ (Real.one_le_cosh x)
  have wp : 0 ≤ w := by dsimp [w]; positivity
  have wy : w ≤ y/2 := by dsimp [w]; linarith [mul_le_mul_of_nonneg_left su hy]
  have wu : w ≤ 1/2 := by linarith
  have h := log_remainder wp (show w < 1 by linarith) 2
  norm_num [Finset.sum_range_succ] at h
  have tail : -Real.log (1-w)-(w+w^2/2) ≤ 2*w^3/3 := by
    apply le_trans (show -Real.log (1-w)-(w+w^2/2) ≤ w^3/(3*(1-w)) by linarith [h.2])
    apply (div_le_iff₀ (by linarith : 0 < (3:ℝ)*(1-w))).2
    nlinarith only [mul_nonneg (pow_nonneg wp 3) (show 0 ≤ 1-2*w by linarith)]
  have tail' := pow_le_pow_left₀ wp wy 3
  obtain ⟨slo,shi⟩ := sech_bounds x
  change 0 ≤ s-1+x^2/2 at slo
  change s-1+x^2/2 ≤ 2*x^4 at shi
  have upper := mul_le_mul_of_nonneg_left shi hy
  have lower := mul_nonneg hy slo
  have sqlo : 1-s^2 ≤ x^2 := by
    have p := mul_le_mul (by linarith : 1-s ≤ x^2/2)
      (by linarith : 1+s ≤ 2) (by linarith) (by positivity)
    nlinarith only [p]
  have squ : s^2 ≤ 1 := pow_le_one₀ spos su
  have sqgap := mul_le_mul_of_nonneg_left sqlo (sq_nonneg y)
  have sqtop := mul_le_mul_of_nonneg_left squ (sq_nonneg y)
  change |-Real.log (1-w)-(y/2-y*x^2/4+y^2/8)| ≤ _
  rw [abs_le]
  dsimp [w] at tail tail' h ⊢
  constructor <;> nlinarith only [tail,tail',h.1,upper,lower,sqgap,sqtop,mul_nonneg hy (pow_nonneg (sq_nonneg x) 2),pow_nonneg hy 3,
      mul_nonneg (sq_nonneg y) (sq_nonneg x)]

def expectation (rate : ℝ≥0) (f : ℕ × ℕ → ℝ) : ℝ :=
  ∫ d, f d ∂(poissonMeasure rate).prod (poissonMeasure rate)

/-- Explicit site contribution of log cosh with a sixth-moment allowance. -/
theorem log_cosh_expectation_bounds (rate : ℝ≥0) (h : ℝ) :
    let v := 2*(rate:ℝ)
    let b := v*h^2
    let D := expectation rate (fun d => Real.log (Real.cosh (imbalance h d)))-v*Real.log (Real.cosh h);
    -(v*h^6)/45 ≤ D+b^2/4 ∧
      D+b^2/4 ≤ (b*h^4+15*b^2*h^2+15*b^3)/45 := by
  let μ := (poissonMeasure rate).prod (poissonMeasure rate)
  let x := imbalance h
  let v := 2*(rate:ℝ)
  let b := v*h^2
  let f (d : ℕ × ℕ) := Real.log (Real.cosh (x d))
  have e2 : (∫ d, (x d)^2 ∂μ) = b := by
    have e := expected_imbalance_power rate h 0 2
    simpa [μ,x,b,v,weightedMoment_2 rate (show (0:ℝ) ≤ 1 by norm_num),mul_comm] using e
  have e4 : (∫ d, (x d)^4 ∂μ) = b*h^2+3*b^2 := by
    have e := expected_imbalance_power rate h 0 4
    simp only [neg_zero,zero_mul,Real.exp_zero,one_mul,weightedMoment_4 rate (show (0:ℝ) ≤ 1 by norm_num),
      mul_one,sub_self,mul_zero,Real.exp_zero,one_mul] at e
    convert! e using 1
    dsimp [b,v]; ring
  have e6 : (∫ d, (x d)^6 ∂μ) = b*h^4+15*b^2*h^2+15*b^3 := by
    have e := expected_imbalance_power rate h 0 6
    simp only [neg_zero,zero_mul,Real.exp_zero,one_mul,weightedMoment_6 rate (show (0:ℝ) ≤ 1 by norm_num),
      mul_one,sub_self,mul_zero,Real.exp_zero,one_mul] at e
    convert! e using 1
    dsimp [b,v]; ring
  have hi : Integrable f μ := by
    have hb := (imbalance_integrable rate h 1).norm
    apply hb.mono' Measurable.of_discrete.aestronglyMeasurable
    exact ae_of_all _ fun d => by simpa [f,x,pow_one,Real.norm_eq_abs] using norm_log_cosh_le (x d)
  have i2 := (imbalance_integrable rate h 2).div_const (2:ℝ)
  have i4 := (imbalance_integrable rate h 4).div_const (12:ℝ)
  have i6 := (imbalance_integrable rate h 6).div_const (45:ℝ)
  have ifull : Integrable (fun d => f d-(x d)^2/2+(x d)^4/12) μ := (hi.sub i2).add i4
  have base : Integrable (fun d => f d-(x d)^2/2) μ := hi.sub i2
  have rew : (∫ d, f d-(x d)^2/2+(x d)^4/12 ∂μ) =
      (∫ d, f d ∂μ)-b/2+(b*h^2+3*b^2)/12 := by
    rw [integral_add base i4,integral_sub hi i2,integral_div,integral_div,e2,e4]
  have hlo : 0 ≤ ∫ d, f d-(x d)^2/2+(x d)^4/12 ∂μ := integral_nonneg (μ:=μ) (fun d => (log_cosh_bounds (x d)).1)
  have hhi := integral_mono ifull i6 (fun d => (log_cosh_bounds (x d)).2)
  change 0 ≤ ∫ d, f d-(x d)^2/2+(x d)^4/12 ∂μ at hlo
  change (∫ d, f d-(x d)^2/2+(x d)^4/12 ∂μ) ≤ ∫ d, (x d)^6/45 ∂μ at hhi
  rw [rew] at hlo hhi
  rw [integral_div,e6] at hhi
  have low := mul_nonneg (show 0 ≤ v by dsimp [v]; positivity) (log_cosh_bounds h).1
  have high := mul_le_mul_of_nonneg_left (log_cosh_bounds h).2 (show 0 ≤ v by dsimp [v]; positivity)
  change -(v*h^6)/45 ≤ (∫ d, f d ∂μ)-v*Real.log (Real.cosh h)+b^2/4 ∧
    (∫ d, f d ∂μ)-v*Real.log (Real.cosh h)+b^2/4 ≤ (b*h^4+15*b^2*h^2+15*b^3)/45
  dsimp [b] at hlo hhi ⊢
  constructor <;> linarith only [hlo,hhi,low,high]

/-- Weighted moments of the physical fields. -/
def weightedField (h : ℝ) (j q : ℕ) (d : ℕ × ℕ) := attenuation h d ^ j * (imbalance h d)^q
def massTilt (rate : ℝ≥0) (h : ℝ) (j : ℕ) := Real.exp (2*(rate:ℝ)*(Real.exp (-(j:ℝ)*h)-1))
def varianceTilt (rate : ℝ≥0) (h : ℝ) (j : ℕ) := 2*(rate:ℝ)*h^2*Real.exp (-(j:ℝ)*h)

private theorem attenuation_power (h : ℝ) (j : ℕ) (d : ℕ × ℕ) :
    (attenuation h d)^j = Real.exp (-(j:ℝ)*h*((d.1:ℝ)+d.2)) := by
  unfold attenuation
  rw [←Real.exp_nat_mul]
  congr 1; ring

private theorem field_moment (rate : ℝ≥0) (h : ℝ) (j q : ℕ) :
    expectation rate (weightedField h j q) = h^q * weightedMoment rate (Real.exp (-(j:ℝ)*h)) q := by
  simpa only [expectation,weightedField,attenuation_power] using expected_imbalance_power rate h j q

theorem field_moment_zero (rate : ℝ≥0) (h : ℝ) (j : ℕ) :
    expectation rate (weightedField h j 0) = massTilt rate h j := by
  simpa [expectation,weightedField,attenuation_power,massTilt] using tilted_transform rate h j 0

theorem field_moment_two (rate : ℝ≥0) (h : ℝ) (j : ℕ) :
    expectation rate (weightedField h j 2) = massTilt rate h j * varianceTilt rate h j := by
  rw [field_moment,weightedMoment_2 rate (Real.exp_pos _).le]
  dsimp [massTilt,varianceTilt]
  ring

theorem field_moment_four (rate : ℝ≥0) (h : ℝ) (j : ℕ) :
    let b := varianceTilt rate h j
    expectation rate (weightedField h j 4) = massTilt rate h j * (b*h^2+3*b^2) := by
  rw [field_moment,weightedMoment_4 rate (Real.exp_pos _).le]
  dsimp [massTilt,varianceTilt]
  ring

private theorem field_integrable (rate : ℝ≥0) {h : ℝ} (hh : 0 ≤ h) (j q : ℕ) :
    Integrable (weightedField h j q) ((poissonMeasure rate).prod (poissonMeasure rate)) := by
  apply (imbalance_integrable rate h q).norm.mono' Measurable.of_discrete.aestronglyMeasurable
  apply ae_of_all
  intro d
  have bound : attenuation h d ≤ 1 :=
    Real.exp_le_one_iff.mpr (mul_nonpos_of_nonpos_of_nonneg (neg_nonpos.mpr hh) (by positivity))
  have hn : 0 ≤ attenuation h d := (Real.exp_pos _).le
  rw [weightedField,norm_mul,Real.norm_eq_abs ((attenuation h d)^j),
    abs_of_nonneg (pow_nonneg hn _)]
  exact mul_le_of_le_one_left (norm_nonneg _) (pow_le_one₀ hn bound)

/-- Quantitative remainder for the actual expectation of the nonlinear
site correction, expressed through the exact tilted fields. -/
theorem free_score_error (rate : ℝ≥0) {h : ℝ} (hh : 0 ≤ h) :
    let m := massTilt rate h
    let b := varianceTilt rate h
    |-(expectation rate (fun d => Real.log (1-freeCorrection h d))) -
       (m 1/2-m 1*b 1/4+m 2/8)| ≤
      m 1*(b 1*h^2+3*(b 1)^2)+m 2*b 2/8+m 3/12 := by
  let μ := (poissonMeasure rate).prod (poissonMeasure rate)
  let Z := weightedField h
  let L (d : ℕ × ℕ) := Real.log (1-freeCorrection h d)
  let A (d : ℕ × ℕ) := Z 1 0 d/2-Z 1 2 d/4+Z 2 0 d/8
  let B (d : ℕ × ℕ) := Z 1 4 d+Z 2 2 d/8+Z 3 0 d/12
  have coeff (j q : ℕ) : Integrable (Z j q) μ := field_integrable rate hh _ _
  have lInt : Integrable L μ := correction_integrable rate h hh
  have part : Integrable (fun d => Z 1 0 d/2-Z 1 2 d/4) μ := ((coeff 1 0).div_const _).sub ((coeff 1 2).div_const _)
  have part' : Integrable (fun d => Z 1 4 d+Z 2 2 d/8) μ := (coeff 1 4).add ((coeff 2 2).div_const _)
  have intA : Integrable A μ := part.add ((coeff 2 0).div_const _)
  have intB : Integrable B μ := part'.add ((coeff 3 0).div_const _)
  have point (d : ℕ × ℕ) : |-L d-A d| ≤ B d := by
    have hu : attenuation h d ≤ 1 := Real.exp_le_one_iff.mpr <|
      mul_nonpos_of_nonpos_of_nonneg (neg_nonpos.mpr hh) (by positivity)
    have e := point_correction_error (imbalance h d) (attenuation h d) (Real.exp_pos _).le hu
    simpa only [L,A,B,Z,weightedField,pow_zero,pow_one,mul_one,one_mul,freeCorrection,div_eq_mul_inv,
      mul_inv_rev,mul_assoc,mul_left_comm,mul_comm] using e
  have bot := integral_mono intB.neg (lInt.neg.sub intA) (fun d => (abs_le.mp (point d)).1)
  have top := integral_mono (lInt.neg.sub intA) intB (fun d => (abs_le.mp (point d)).2)
  change (∫ d, -B d ∂μ) ≤ ∫ d, -L d-A d ∂μ at bot
  change (∫ d, -L d-A d ∂μ) ≤ ∫ d, B d ∂μ at top
  rw [integral_sub (show Integrable (fun d => -L d) μ from lInt.neg) intA,integral_neg,integral_neg] at bot
  rw [integral_sub (show Integrable (fun d => -L d) μ from lInt.neg) intA,integral_neg] at top
  have integralA : (∫ d, A d ∂μ) =
      massTilt rate h 1/2-massTilt rate h 1*varianceTilt rate h 1/4+massTilt rate h 2/8 := by
    unfold A
    rw [integral_add part ((coeff 2 0).div_const _),integral_sub ((coeff 1 0).div_const _) ((coeff 1 2).div_const _),
      integral_div,integral_div,integral_div]
    change expectation rate (weightedField h 1 0)/2-expectation rate (weightedField h 1 2)/4+expectation rate (weightedField h 2 0)/8 = _
    rw [field_moment_zero,field_moment_two,field_moment_zero]
  have integralB : (∫ d, B d ∂μ) = massTilt rate h 1*(varianceTilt rate h 1*h^2+3*(varianceTilt rate h 1)^2)
      +massTilt rate h 2*varianceTilt rate h 2/8+massTilt rate h 3/12 := by
    unfold B
    rw [integral_add part' ((coeff 3 0).div_const _),integral_add (coeff 1 4) ((coeff 2 2).div_const _),
      integral_div,integral_div]
    change expectation rate (weightedField h 1 4)+expectation rate (weightedField h 2 2)/8+expectation rate (weightedField h 3 0)/12 = _
    rw [field_moment_four,field_moment_two,field_moment_zero]
  rw [integralA,integralB] at bot top
  exact abs_le.mpr ⟨bot,top⟩

/-- Uniform bounds used in reducing the point score at the center density. -/
private theorem small_parameters {k : ℕ} (hk : 11 ≤ k) :
    0 < Common.p k ∧ Common.p k ≤ 1/2048 ∧ (k:ℝ)*Common.p k ≤ 11/2048 := by
  refine ⟨by unfold Common.p; positivity,?_,?_⟩
  · exact (pow_le_pow_of_le_one (by norm_num : (0:ℝ) ≤ 1/2) (by norm_num) hk).trans (by norm_num)
  · induction k, hk using Nat.le_induction with
    | base => norm_num [Common.p]
    | succ k hk ih =>
      have hn : (1:ℝ) ≤ k := by exact_mod_cast (show 1 ≤ k by omega)
      have hp : 0 ≤ Common.p k := by unfold Common.p; positivity
      rw [show Common.p (k+1) = Common.p k/2 by unfold Common.p; rw [pow_succ]; ring,Nat.cast_add_one]
      nlinarith only [mul_nonneg (sub_nonneg.mpr hn) hp,ih]

/-- Bounds on the logarithmic field and square-root attenuation. -/
theorem field_scales {p : ℝ} (hp : 0 < p) (pu : p ≤ 1/2048) :
    let h := -Real.log (1-2*p)/2
    let z := 1-Real.exp (-h)
    p ≤ h ∧ h ≤ p+2*p^2 ∧ p ≤ z ∧ z ≤ p+p^2 ∧
    0 ≤ z-p-p^2/2 ∧ z-p-p^2/2 ≤ 2*p^3 := by
  let h := -Real.log (1-2*p)/2
  let z := 1-Real.exp (-h)
  have base := log_remainder (by linarith only [hp] : 0 ≤ 2*p) (by linarith only [pu] : 2*p < 1) 1
  norm_num [Finset.sum_range_succ] at base
  have hlo : p ≤ h := by dsimp [h]; linarith only [base.1]
  have hhi : h ≤ p+2*p^2 := by
    have cap : (2*p)^2/(2*(1-2*p)) ≤ 4*p^2 := by
      apply (div_le_iff₀ (by linarith only [pu] : (0:ℝ)<2*(1-2*p))).2
      nlinarith only [mul_nonneg (sq_nonneg p) (show 0 ≤ 1-4*p by linarith only [pu])]
    dsimp [h]; linarith only [base.2,cap]
  have hz : 0 ≤ z := sub_nonneg.mpr (Real.exp_le_one_iff.mpr (neg_nonpos.mpr (hp.le.trans hlo)))
  have zu : z ≤ 1 := sub_le_self _ (Real.exp_pos _).le
  have raw : Real.exp (-h)^2 = 1-2*p := by
    rw [sq,←Real.exp_add,show -h+-h = Real.log (1-2*p) by dsimp [h]; ring,Real.exp_log (by linarith only [pu])]
  have quad : z-p=z^2/2 := by dsimp [z]; nlinarith only [raw]
  have zl : p ≤ z := by nlinarith only [quad,sq_nonneg z]
  have twice : z ≤ 2*p := by nlinarith only [quad,mul_nonneg hz (sub_nonneg.mpr zu)]
  have square := pow_le_pow_left₀ hz twice 2
  have tight : z ≤ (11/10)*p := by
    nlinarith only [quad,square,mul_nonneg hp.le (show 0 ≤ 1/10-2*p by linarith only [pu])]
  have zup : z ≤ p+p^2 := by nlinarith only [quad,pow_le_pow_left₀ hz tight 2,sq_nonneg p]
  have rest := mul_le_mul (sub_le_iff_le_add.mpr (show z ≤ p^2+p by linarith only [zup]))
    (show z+p ≤ 3*p by linarith only [twice]) (show 0 ≤ z+p by linarith only [zl,hp]) (sq_nonneg _)
  exact ⟨hlo,hhi,zl,zup,by nlinarith only [quad,pow_le_pow_left₀ hp.le zl 2],
    by nlinarith only [quad,rest,pow_nonneg hp.le 3]⟩

private theorem log2_range : 69/100 ≤ Real.log 2 ∧ Real.log 2 ≤ 7/10 := by
  constructor <;> linarith only [Real.log_two_gt_d9,Real.log_two_lt_d9]

/-- The first two terms of the exponent of the first tilted mass. -/
private theorem tilt_one_exponent {p z : ℝ} (hp : 0 < p)
    (zl : p ≤ z) (zu : z ≤ p+p^2) (el : 0 ≤ z-p-p^2/2) (eu : z-p-p^2/2 ≤ 2*p^3) :
    let L := Real.log 2
    let d := (1+L)/2
    |(L/p-d)*z - L+p/2| ≤ 2*p^2 := by
  let L := Real.log 2
  let d := (1+L)/2
  have lp := log2_range.1
  have lu := log2_range.2
  change 69/100 ≤ L at lp
  change L ≤ 7/10 at lu
  have dlo : 0 ≤ d := by dsimp [d]; linarith only [lp]
  have du : d ≤ 1 := by dsimp [d]; linarith only [lu]
  have er := mul_le_mul_of_nonneg_left eu (by linarith only [lp] : 0 ≤ L)
  have er0 := mul_nonneg (by linarith only [lp] : 0 ≤ L) el
  have step : ((L/p-d)*z - L+p/2)*p = L*(z-p-p^2/2)-p*d*(z-p) := by
    dsimp [d]; field_simp; ring
  change |(L/p-d)*z - L+p/2| ≤ 2*p^2
  have dz := mul_le_mul du (show z-p ≤ p^2 by linarith only [zu]) (sub_nonneg.mpr zl) zero_le_one
  have erup := mul_le_mul_of_nonneg_right lu (pow_nonneg hp.le 3)
  have scaled := mul_le_mul_of_nonneg_left dz hp.le
  have scaled0 := mul_nonneg (mul_nonneg hp.le dlo) (sub_nonneg.mpr zl)
  rw [abs_le]
  constructor <;> apply (le_of_mul_le_mul_right _ hp) <;>
    nlinarith only [step,er,er0,erup,scaled,scaled0,pow_nonneg hp.le 3]

private theorem mass_scales {k : ℕ} (hk : 11 ≤ k) :
    let p := Common.p k
    let K : ℝ := k
    let L := Real.log 2
    let d := (1+L)/2
    let t := L/p-d
    let v := K*t
    let h := -Real.log (1-2*p)/2
    let m (j : ℕ) := Real.exp (v*(Real.exp (-(j:ℝ)*h)-1))
    |m 1-p-K*p^2/2| ≤ K^2*p^3 ∧ |m 2-p^2| ≤ 2*K*p^3 ∧ m 3 ≤ 2*p^3 := by
  let p := Common.p k
  let K : ℝ := k
  let L := Real.log 2
  let d := (1+L)/2
  let t := L/p-d
  let v := K*t
  let h := -Real.log (1-2*p)/2
  let z := 1-Real.exp (-h)
  let m (j : ℕ) := Real.exp (v*(Real.exp (-(j:ℝ)*h)-1))
  obtain ⟨hp,pu,kpu⟩ := small_parameters hk
  change 0 < p at hp
  change p ≤ 1/2048 at pu
  change K*p ≤ 11/2048 at kpu
  have Klo : 11 ≤ K := by dsimp [K]; exact_mod_cast hk
  have K0 : 0 ≤ K := by linarith only [Klo]
  have dlo : 0 ≤ d := by dsimp [d,L]; linarith only [log2_range.1]
  have du : d ≤ 17/20 := by dsimp [d,L]; linarith only [log2_range.2]
  have t0 : 0 ≤ t := by
    dsimp [t]; apply sub_nonneg.mpr; apply (le_div_iff₀ hp).2
    have up := mul_le_mul du pu hp.le (by norm_num)
    dsimp [L]; linarith only [up,log2_range.1]
  have v0 : 0 ≤ v := mul_nonneg K0 t0
  have idp : Real.exp (-K*L) = p := by
    change Real.exp (-(k:ℝ)*Real.log 2) = (1/2:ℝ)^k
    rw [neg_mul,←mul_neg,Real.exp_nat_mul,Real.exp_neg,Real.exp_log (by norm_num)]
    norm_num [one_div]
  obtain ⟨hl,hu,zl,zu,el,eu⟩ := field_scales hp pu
  change p ≤ z at zl
  change z ≤ p+p^2 at zu
  change 0 ≤ z-p-p^2/2 at el
  change z-p-p^2/2 ≤ 2*p^3 at eu
  have e := tilt_one_exponent hp zl zu el eu
  change |t*z - L+p/2| ≤ 2*p^2 at e
  let u := K*L-v*z
  have uerr : |u-K*p/2| ≤ 2*K*p^2 := by
    rw [show u-K*p/2= -(K*(t*z-L+p/2)) by dsimp [u,v]; ring,abs_neg,abs_mul,abs_of_nonneg K0]
    linarith only [mul_le_mul_of_nonneg_left e K0]
  have ucut : |u| ≤ (3/5)*(K*p) := by
    have u0 := (abs_le.mp uerr).1
    have u1 := (abs_le.mp uerr).2
    have rp := mul_le_mul_of_nonneg_left pu (mul_nonneg K0 hp.le)
    rw [abs_le]; constructor <;> nlinarith only [u0,u1,rp,mul_nonneg K0 hp.le]
  have U := Real.abs_exp_sub_one_sub_id_le (ucut.trans (by linarith only [kpu]))
  have Usq : u^2 ≤ (9/25)*(K*p)^2 := by
    have sq := pow_le_pow_left₀ (abs_nonneg u) ucut 2
    rw [sq_abs] at sq
    linarith only [sq]
  have mass1 : m 1 = p*Real.exp u := by
    rw [←idp,←Real.exp_add]
    dsimp [m,u,z]
    congr 1; push_cast; ring
  have m1err : |m 1-p-K*p^2/2| ≤ K^2*p^3 := by
    rw [mass1]
    have sum := abs_add_le (Real.exp u-1-u) (u-K*p/2)
    have bound := sum.trans (add_le_add U uerr)
    have rp := mul_nonneg (show 0 ≤ (16/25)*K-2 by linarith only [Klo]) (mul_nonneg K0 (sq_nonneg p))
    have e' : |Real.exp u-1-K*p/2| ≤ K^2*p^2 := by
      rw [show (Real.exp u-1-u)+(u-K*p/2) = Real.exp u-1-K*p/2 by ring] at bound
      nlinarith only [bound,Usq,rp]
    rw [show p*Real.exp u-p-K*p^2/2 = p*(Real.exp u-1-K*p/2) by ring,abs_mul,abs_of_nonneg hp.le]
    nlinarith only [mul_le_mul_of_nonneg_left e' hp.le]
  let V := 2*K*d*p
  have vv : 0 ≤ V := by dsimp [V]; positivity
  have vmax : V ≤ (17/10)*(K*p) := by dsimp [V]; nlinarith only [mul_le_mul_of_nonneg_right du (mul_nonneg K0 hp.le)]
  have max2 : V ≤ 1/100 := by linarith only [vmax,kpu]
  have ee := Real.abs_exp_sub_one_sub_id_le (show |V| ≤ 1 by rw [abs_of_nonneg vv]; linarith only [max2])
  have vz := mul_le_mul_of_nonneg_right max2 vv
  have cap : Real.exp V-1 ≤ 2*K*p := by
    nlinarith only [(abs_le.mp ee).2,vz,vmax,mul_nonneg K0 hp.le]
  have ex2 : Real.exp (-2*h) = 1-2*p := by
    rw [show -2*h=Real.log (1-2*p) by dsimp [h]; ring,Real.exp_log (by linarith only [pu])]
  have mass2 : m 2 = p^2*Real.exp V := by
    rw [←idp,sq,←Real.exp_add,←Real.exp_add]
    dsimp only [m]
    norm_num only [Nat.cast_ofNat]
    rw [ex2]
    congr 1
    dsimp [V,v,t,d]; field_simp; ring
  have m2err : |m 2-p^2| ≤ 2*K*p^3 := by
    rw [mass2,show p^2*Real.exp V-p^2=p^2*(Real.exp V-1) by ring,abs_mul,abs_of_nonneg (sq_nonneg p),
      abs_of_nonneg (sub_nonneg.mpr (Real.one_le_exp vv))]
    nlinarith only [mul_le_mul_of_nonneg_left cap (sq_nonneg p)]
  refine ⟨m1err,m2err,?_⟩
  have ex3 : Real.exp (-3*h) = (1-2*p)*(1-z) := by
    rw [show -3*h=-2*h+(-h) by ring,Real.exp_add,ex2]
    dsimp [z]; ring
  have vpid : v*p = K*(L-d*p) := by dsimp [v,t]; field_simp
  have vl : v*p ≤ K*L := by nlinarith only [vpid,mul_nonneg (mul_nonneg K0 dlo) hp.le]
  have z' : z ≤ 2*p := by
    nlinarith only [zu,mul_nonneg hp.le (show 0 ≤ 1-p by linarith only [pu])]
  have cross : 2*v*p*z ≤ 4*K*p := by
    have a := mul_le_mul_of_nonneg_left z' (mul_nonneg v0 hp.le)
    have b := mul_le_mul_of_nonneg_right vl hp.le
    have c := mul_le_mul_of_nonneg_right log2_range.2 (mul_nonneg K0 hp.le)
    change L*(K*p) ≤ 7/10*(K*p) at c
    nlinarith only [a,b,c,mul_nonneg K0 hp.le]
  have off : v*((1-2*p)*(1-z)-1)+3*K*L ≤ 1/10 := by
    have us := (abs_le.mp ucut).2
    change K*L-v*z ≤ (3/5)*(K*p) at us
    dsimp [V] at vmax
    nlinarith only [us,vpid,cross,vmax,kpu]
  change m 3 ≤ 2*p^3
  dsimp only [m]
  norm_num only [Nat.cast_ofNat]
  rw [ex3]
  calc
    _ ≤ Real.exp (-3*K*L+1/10) := Real.exp_le_exp.mpr (by linarith only [off])
    _ = p^3*Real.exp (1/10) := by rw [←idp,←Real.exp_nat_mul,←Real.exp_add]; congr 1; push_cast; ring
    _ ≤ 2*p^3 := by
      have cut := Real.exp_bound_div_one_sub_of_interval (by norm_num : (0:ℝ) ≤ 1/10) (by norm_num)
      nlinarith only [mul_le_mul_of_nonneg_left cut (pow_nonneg hp.le 3),pow_nonneg hp.le 3]

/-- Accuracy of the zero-tilt variance and its first tilted derivative. -/
private theorem variance_scales {p K h z : ℝ} (hp : 0 < p) (pu : p ≤ 1/2048)
    (hK : 11 ≤ K) (hl : p ≤ h) (hu : h ≤ p+2*p^2) (zl : p ≤ z) (zu : z ≤ p+p^2) :
    let L := Real.log 2
    let d := (1+L)/2
    let t := L/p-d
    let b := K*t*h^2
    0 ≤ b ∧ b ≤ K*p ∧ |b-K*L*p| ≤ 3*K*p^2 ∧
      |b*(1-z)-K*L*p| ≤ 5*K*p^2 := by
  let L := Real.log 2
  let d := (1+L)/2
  let t := L/p-d
  let b := K*t*h^2
  have K0 : 0 ≤ K := by linarith only [hK]
  have llo := log2_range.1
  have lup := log2_range.2
  change 69/100 ≤ L at llo
  change L ≤ 7/10 at lup
  have l0 : 0 ≤ L := by linarith only [llo]
  have d0 : 0 ≤ d := by dsimp [d]; linarith only [llo]
  have dup : d ≤ 1 := by dsimp [d]; linarith only [lup]
  have td : t*p = L-d*p := by dsimp [t]; field_simp
  have tp : 0 ≤ t := by
    apply (le_of_mul_le_mul_right _ hp)
    have dp := mul_le_mul dup pu hp.le zero_le_one
    nlinarith only [td,dp,llo]
  have b0 : 0 ≤ b := mul_nonneg (mul_nonneg K0 tp) (sq_nonneg h)
  have hs : h ≤ (101/100)*p := by
    nlinarith only [hu,mul_le_mul_of_nonneg_left pu hp.le,hp.le]
  have sqd := mul_le_mul (show h-p ≤ 2*p^2 by linarith only [hu])
    (show h+p ≤ 201/100*p by linarith only [hs]) (by linarith only [hl,hp]) (by positivity)
  have delta : h^2-p^2 ≤ (41/10)*p^3 := by nlinarith only [sqd,pow_nonneg hp.le 3]
  have sq0 : 0 ≤ h^2-p^2 := sub_nonneg.mpr (pow_le_pow_left₀ hp.le hl 2)
  have res := mul_le_mul_of_nonneg_left delta tp
  have res0 := mul_nonneg tp sq0
  have dp := mul_le_mul_of_nonneg_right dup (sq_nonneg p)
  have cap := mul_le_mul_of_nonneg_right (show t*p ≤ 7/10 by linarith only [td,lup,mul_nonneg d0 hp.le]) (sq_nonneg p)
  have id : t*h^2-L*p = t*(h^2-p^2)-d*p^2 := by
    nlinarith only [congrArg (fun x : ℝ => x*p) td]
  have er : |t*h^2-L*p| ≤ 3*p^2 := by
    rw [abs_le]; constructor <;> nlinarith only [id,res,res0,dp,cap,mul_nonneg d0 (sq_nonneg p),sq_nonneg p]
  have eb : |b-K*L*p| ≤ 3*K*p^2 := by
    rw [show b-K*L*p=K*(t*h^2-L*p) by dsimp [b]; ring,abs_mul,abs_of_nonneg K0]
    nlinarith only [mul_le_mul_of_nonneg_left er K0]
  have bu : b ≤ K*p := by
    have a := mul_le_mul_of_nonneg_right lup (mul_nonneg K0 hp.le)
    have q := mul_le_mul_of_nonneg_right pu (mul_nonneg K0 hp.le)
    nlinarith only [(abs_le.mp eb).2,a,q,mul_nonneg K0 hp.le]
  have z2 : z ≤ 2*p := by nlinarith only [zu,mul_le_mul_of_nonneg_right pu hp.le,hp.le]
  have bz := mul_le_mul bu z2 (hp.le.trans zl) (mul_nonneg K0 hp.le)
  have bz0 := mul_nonneg b0 (hp.le.trans zl)
  refine ⟨b0,bu,eb,?_⟩
  change |b*(1-z)-K*L*p| ≤ 5*K*p^2
  rw [abs_le]; constructor <;> nlinarith only [(abs_le.mp eb).1,(abs_le.mp eb).2,bz,bz0,mul_nonneg K0 (sq_nonneg p)]
/-- The logarithmic density correction at the center of the large-k window. -/
private theorem baseline_score {p : ℝ} (hp : 0 < p) (pu : p ≤ 1/2048) :
    let L := Real.log 2
    let d := (1+L)/2
    let t := L/p-d
    |L+t*Real.log (1-p)-p/2-(d/2-L/3)*p^2| ≤ p^3 := by
  let L := Real.log 2
  let d := (1+L)/2
  let t := L/p-d
  have lp := log2_range.1
  have lu := log2_range.2
  change 69/100 ≤ L at lp
  change L ≤ 7/10 at lu
  have dp : 0 ≤ d := by dsimp [d]; linarith only [lp]
  have du : d ≤ 1 := by dsimp [d]; linarith only [lu]
  have td : t*p = L-d*p := by dsimp [t]; field_simp
  have t0 : 0 ≤ t := by
    apply (le_of_mul_le_mul_right _ hp)
    nlinarith only [td,mul_le_mul du pu hp.le zero_le_one,lp]
  have tp : t*p ≤ 1 := by nlinarith only [td,lu,mul_nonneg dp hp.le]
  let R := -Real.log (1-p)-(p+p^2/2+p^3/3)
  have e := log_remainder hp.le (by linarith only [pu] : p < 1) 3
  norm_num [Finset.sum_range_succ] at e
  have rl : 0 ≤ R := by dsimp [R]; linarith only [e.1]
  have ru : R ≤ p^4 := by
    apply le_trans (show R ≤ p^4/(4*(1-p)) by dsimp [R]; linarith only [e.2])
    apply (div_le_iff₀ (by linarith only [pu] : 0 < 4*(1-p))).2
    nlinarith only [mul_nonneg (pow_nonneg hp.le 4) (show 0 ≤ 3-4*p by linarith only [pu])]
  have id : L+t*Real.log (1-p)-p/2-(d/2-L/3)*p^2 = d*p^3/3-t*R := by
    dsimp [R,d,t]; field_simp; ring
  change |L+t*Real.log (1-p)-p/2-(d/2-L/3)*p^2| ≤ p^3
  rw [id,abs_le]
  constructor <;> nlinarith only [mul_le_mul_of_nonneg_left ru t0,mul_nonneg t0 rl,
    mul_le_mul_of_nonneg_right tp (pow_nonneg hp.le 3),mul_nonneg dp (pow_nonneg hp.le 3),
    mul_le_mul_of_nonneg_right du (pow_nonneg hp.le 3),pow_nonneg hp.le 3]

private theorem cosh_score_error {p K h b D : ℝ} (hp : 0 < p) (pu : p ≤ 1/2048) (hK : 11 ≤ K)
    (hl : p ≤ h) (hu : h ≤ p+2*p^2) (b0 : 0 ≤ b) (bu : b ≤ K*p)
    (be : |b-K*Real.log 2*p| ≤ 3*K*p^2)
    (bot : -(b*h^4)/45 ≤ D+b^2/4)
    (top : D+b^2/4 ≤ (b*h^4+15*b^2*h^2+15*b^3)/45) :
    |D+(K*Real.log 2*p)^2/4| ≤ K^3*p^3/2 := by
  let u := K*p
  let a := K*Real.log 2*p
  have k0 : 0 ≤ K := by linarith only [hK]
  have u0 : 0 ≤ u := mul_nonneg k0 hp.le
  have a0 : 0 ≤ a := by dsimp [a]; positivity
  have au : a ≤ u := by dsimp [a,u]; nlinarith only [mul_le_mul_of_nonneg_right log2_range.2 (mul_nonneg k0 hp.le),mul_nonneg k0 hp.le]
  have bound := abs_mul (b-a) (b+a)
  rw [abs_of_nonneg (add_nonneg b0 a0)] at bound
  have gap : |b^2-a^2| ≤ 6*K^2*p^3 := by
    rw [show b^2-a^2=(b-a)*(b+a) by ring,bound]
    change |b-a| ≤ 3*K*p^2 at be
    have e := mul_le_mul be (show b+a ≤ 2*u by change b ≤ u at bu; linarith only [au,bu])
      (add_nonneg b0 a0) (by positivity)
    dsimp [u] at e; linarith only [e]
  have hum : h ≤ 2*p := by nlinarith only [hu,mul_le_mul_of_nonneg_right pu hp.le,hp.le]
  have h2 : h^2 ≤ u/1000 := by
    dsimp [u]
    nlinarith only [pow_le_pow_left₀ (hp.le.trans hl) hum 2,mul_le_mul_of_nonneg_right pu hp.le,
      mul_le_mul_of_nonneg_right hK hp.le,hp.le]
  change b ≤ u at bu
  have term4 := mul_le_mul bu (pow_le_pow_left₀ (sq_nonneg h) h2 2) (sq_nonneg (h^2)) u0
  have term2 := mul_le_mul (pow_le_pow_left₀ b0 bu 2) h2 (sq_nonneg h) (sq_nonneg u)
  have term0 := pow_le_pow_left₀ b0 bu 3
  have kk := mul_nonneg (show 0 ≤ K-11 by linarith only [hK]) (mul_nonneg (sq_nonneg K) (pow_nonneg hp.le 3))
  have g1 := (abs_le.mp gap).1
  have g2 := (abs_le.mp gap).2
  change |D+a^2/4| ≤ _
  dsimp [u] at term4 term2 term0
  rw [abs_le]; constructor <;> nlinarith only [term4,term2,term0,bot,top,kk,g1,g2,mul_nonneg (pow_nonneg k0 3) (pow_nonneg hp.le 3)]

private theorem free_remainder_bound {p K h m1 m2 m3 b1 b2 : ℝ} (hp : 0 < p) (pu : p ≤ 1/2048)
    (hK : 11 ≤ K) (hl : p ≤ h) (hu : h ≤ p+2*p^2) (kpu : K*p ≤ 11/2048)
    (m1e : |m1-p-K*p^2/2| ≤ K^2*p^3) (m2e : |m2-p^2| ≤ 2*K*p^3)
    (m3u : m3 ≤ 2*p^3) (b10 : 0 ≤ b1) (b1u : b1 ≤ K*p) (b2u : b2 ≤ K*p)
    (b2p : 0 ≤ b2) :
    m1*(b1*h^2+3*b1^2)+m2*b2/8+m3/12 ≤ 4*K^2*p^3 := by
  have k0 : 0 ≤ K := by linarith only [hK]
  have u0 : 0 ≤ K*p := mul_nonneg k0 hp.le
  have h2 : h^2 ≤ 4*p^2 := by
    have times := mul_le_mul_of_nonneg_left pu hp.le
    have e := pow_le_pow_left₀ (hp.le.trans hl) (show h ≤ 2*p by nlinarith only [hu,times,hp.le]) 2
    linarith only [e]
  have p2 := mul_le_mul_of_nonneg_right kpu hp.le
  have p3 := mul_le_mul_of_nonneg_right (pow_le_pow_left₀ u0 kpu 2) hp.le
  have m1u : m1 ≤ (101/100)*p := by nlinarith only [(abs_le.mp m1e).2,p2,p3,hp.le]
  have m2u : m2 ≤ (102/100)*p^2 := by nlinarith only [(abs_le.mp m2e).2,mul_le_mul_of_nonneg_right kpu (sq_nonneg p),sq_nonneg p]
  have i2 := pow_le_pow_left₀ b10 b1u 2
  have i1 := mul_le_mul b1u h2 (sq_nonneg h) u0
  have f1 := mul_le_mul m1u (show b1*h^2+3*b1^2 ≤ (K*p)*(4*p^2)+3*(K*p)^2 by linarith only [i2,i1])
    (by positivity) (by positivity)
  have f2 := mul_le_mul m2u b2u b2p (by positivity)
  have lk := mul_nonneg (show 0 ≤ K-11 by linarith only [hK]) (mul_nonneg k0 (pow_nonneg hp.le 3))
  have lk' := mul_le_mul_of_nonneg_right hK (pow_nonneg hp.le 3)
  have pp := mul_le_mul_of_nonneg_right pu (mul_nonneg k0 (pow_nonneg hp.le 3))
  nlinarith only [f1,f2,m3u,lk,lk',pp,pow_nonneg hp.le 3]
private theorem first_cross_moment {p K m b : ℝ} (hp : 0 < p) (hK : 11 ≤ K)
    (ku : K*p ≤ 11/2048) (mE : |m-p-K*p^2/2| ≤ K^2*p^3)
    (b0 : 0 ≤ b) (bu : b ≤ K*p) (be : |b-K*Real.log 2*p| ≤ 5*K*p^2) :
    |m*b-K*Real.log 2*p^2| ≤ 2*K^2*p^3 := by
  have kp := mul_nonneg (show 0 ≤ K by linarith only [hK]) hp.le
  have kpp := mul_nonneg (show 0 ≤ K by linarith only [hK]) (sq_nonneg p)
  have e := mul_le_mul_of_nonneg_right ku kpp
  have mp : |m-p| ≤ K*p^2 := by
    rw [abs_le]; constructor <;> nlinarith only [(abs_le.mp mE).1,(abs_le.mp mE).2,e,kpp]
  rw [show m*b-K*Real.log 2*p^2 = (m-p)*b+p*(b-K*Real.log 2*p) by ring]
  apply (abs_add_le _ _).trans
  rw [abs_mul,abs_mul,abs_of_nonneg b0,abs_of_nonneg hp.le]
  have e1 := mul_le_mul mp bu b0 kpp
  have e2 := mul_le_mul_of_nonneg_left be hp.le
  have kk := mul_le_mul_of_nonneg_right hK (mul_nonneg (show 0 ≤ K by linarith only [hK]) (pow_nonneg hp.le 3))
  nlinarith only [e1,e2,kk,mul_nonneg (show 0 ≤ K by linarith only [hK]) (pow_nonneg hp.le 3)]

private theorem assemble_score {K p S A D F m1 m2 b1 : ℝ} (hp : 0 < p) (hK : 11 ≤ K)
    (id : -S=A+D-F)
    (ae : |A-p/2-((1+Real.log 2)/4-Real.log 2/3)*p^2| ≤ p^3)
    (de : |D+(K*Real.log 2*p)^2/4| ≤ K^3*p^3/2)
    (fe : |F-(m1/2-m1*b1/4+m2/8)| ≤ 4*K^2*p^3)
    (m1e : |m1-p-K*p^2/2| ≤ K^2*p^3) (m2e : |m2-p^2| ≤ 2*K*p^3)
    (ce : |m1*b1-K*Real.log 2*p^2| ≤ 2*K^2*p^3) :
    |S-p^2*(-1/8+Real.log 2/12+(1-Real.log 2)*K/4+(Real.log 2)^2*K^2/4)| ≤ 2*K^3*p^3 := by
  have k0 : 0 ≤ K := by linarith only [hK]
  have a0 := mul_le_mul_of_nonneg_right hK (pow_nonneg hp.le 3)
  have a1 := mul_le_mul_of_nonneg_right hK (mul_nonneg k0 (pow_nonneg hp.le 3))
  have a2 := mul_le_mul_of_nonneg_right hK (mul_nonneg (sq_nonneg K) (pow_nonneg hp.le 3))
  rw [abs_le] at ae de fe m1e m2e ce ⊢
  constructor <;> nlinarith only [ae.1,ae.2,de.1,de.2,fe.1,fe.2,m1e.1,m1e.2,m2e.1,m2e.2,ce.1,ce.2,id,a0,a1,a2,pow_nonneg hp.le 3]

set_option maxHeartbeats 2000000 in
/-- The actual ordinary point trial at the center of the large-k density window. -/
theorem center_score_expansion (k : ℕ) (hk : 11 ≤ k) :
    let p := Common.p k
    let K : ℝ := k
    let L := Real.log 2
    let t := L/p-(1+L)/2
    |score k (by omega) t.toNNReal initial -
      p^2*(-1/8+L/12+(1-L)*K/4+L^2*K^2/4)| ≤ 2*K^3*p^3 := by
  let p := Common.p k
  let K : ℝ := k
  let L := Real.log 2
  let t := L/p-(1+L)/2
  let h := -Real.log (1-2*p)/2
  let z := 1-Real.exp (-h)
  let rate := countRate k t.toNNReal
  let V := K*t
  let m := massTilt rate h
  let b := varianceTilt rate h
  let B := V*h^2
  let D := expectation rate (fun d => Real.log (Real.cosh (imbalance h d)))-V*Real.log (Real.cosh h)
  let F := -(expectation rate (fun d => Real.log (1-freeCorrection h d)))
  obtain ⟨hp,pu,ku⟩ := small_parameters hk
  change 0 < p at hp
  change p ≤ 1/2048 at pu
  change K*p ≤ 11/2048 at ku
  have hK : 11 ≤ K := by dsimp [K]; exact_mod_cast hk
  have t0 : 0 ≤ t := by
    apply sub_nonneg.mpr; apply (le_div_iff₀ hp).2
    have dl : (1+L)/2 ≤ 1 := by dsimp [L]; linarith only [log2_range.2]
    have up := mul_le_mul dl pu hp.le zero_le_one
    change _ ≤ Real.log 2
    linarith only [up,log2_range.1]
  have rV : 2*(rate:ℝ) = V := by dsimp [V,rate,countRate,K]; push_cast; rw [max_eq_left t0]; ring
  have eqH : logHalf (halfProduct (k-1) (by omega)) = h := by
    have d : Common.p (k-1)=2*p := by
      dsimp [p,Common.p]
      conv_rhs => rw [show k=(k-1)+1 by omega,pow_succ]
      ring
    change -Real.log (1-Common.p (k-1))/2 = _
    rw [d]
  have id := score_identity k (by omega) t.toNNReal
  simp only [eqH,Real.coe_toNNReal _ t0] at id
  change -score k _ t.toNNReal initial = L+t*Real.log (1-p)+D+expectation rate (fun d => Real.log (1-freeCorrection h d)) at id
  have idS : -score k (by omega) t.toNNReal initial = L+t*Real.log (1-p)+D-F := by dsimp [F]; linarith only [id]
  obtain ⟨hl,hu,zl,zu,_,_⟩ := field_scales hp pu
  change p ≤ h at hl
  change h ≤ p+2*p^2 at hu
  change p ≤ z at zl
  change z ≤ p+p^2 at zu
  obtain ⟨b0,bu,be,be1⟩ := variance_scales hp pu hK hl hu zl zu
  change 0 ≤ B at b0
  change B ≤ K*p at bu
  change |B-K*L*p| ≤ 3*K*p^2 at be
  have bm (j : ℕ) : b j = B*Real.exp (-(j:ℝ)*h) := by
    dsimp only [b,varianceTilt,B]; rw [rV]
  have bp (j : ℕ) : 0 ≤ b j := by rw [bm]; positivity
  have bup (j : ℕ) : b j ≤ K*p := by
    rw [bm]
    apply le_trans _ bu
    apply mul_le_of_le_one_right b0
    apply Real.exp_le_one_iff.mpr
    exact mul_nonpos_of_nonpos_of_nonneg (neg_nonpos.mpr (Nat.cast_nonneg j)) (hp.le.trans hl)
  have b1 : b 1=B*(1-z) := by rw [bm]; dsimp [z]; norm_num
  change |B*(1-z)-K*L*p| ≤ 5*K*p^2 at be1
  rw [←b1] at be1
  have masses := mass_scales hk
  have mform (j : ℕ) : m j = Real.exp (V*(Real.exp (-(j:ℝ)*h)-1)) := by dsimp [m,massTilt]; rw [rV]
  have m1 : |m 1-p-K*p^2/2| ≤ K^2*p^3 := by rw [mform]; exact masses.1
  have m2 : |m 2-p^2| ≤ 2*K*p^3 := by rw [mform]; exact masses.2.1
  have m3 : m 3 ≤ 2*p^3 := by rw [mform]; exact masses.2.2
  have e := log_cosh_expectation_bounds rate h
  dsimp only at e
  rw [rV] at e
  change -(V*h^6)/45 ≤ D+B^2/4 ∧ D+B^2/4 ≤ (B*h^4+15*B^2*h^2+15*B^3)/45 at e
  have lo : -(B*h^4)/45 ≤ D+B^2/4 := by dsimp [B]; nlinarith only [e.1]
  have de := cosh_score_error hp pu hK hl hu b0 bu be lo e.2
  have fe := (free_score_error rate (hp.le.trans hl)).trans (free_remainder_bound hp pu hK hl hu ku m1 m2 m3 (bp 1) (bup 1) (bup 2) (bp 2))
  have ce := first_cross_moment hp hK ku m1 (bp 1) (bup 1) be1
  have ae : |L+t*Real.log (1-p)-p/2-((1+L)/4-L/3)*p^2| ≤ p^3 := by
    rw [show (1+L)/4 = (1+L)/2/2 by ring]
    exact baseline_score hp pu
  exact assemble_score hp hK idS ae de fe m1 m2 ce

/-- A numerical consequence of the uniform expansion, on the exact
ordinary initial law, at every center with k ≥ 11. -/
theorem center_score_bounds (k : ℕ) (hk : 11 ≤ k) :
    let p := Common.p k
    let t := Real.log 2/p-(1+Real.log 2)/2
    (105/1000:ℝ)*(k:ℝ)^2*p^2 < score k (by omega) t.toNNReal initial ∧
    score k (by omega) t.toNNReal initial < (14/100:ℝ)*(k:ℝ)^2*p^2 := by
  let p := Common.p k
  let K : ℝ := k
  let L := Real.log 2
  let t := L/p-(1+L)/2
  let S := score k (by omega) t.toNNReal initial
  obtain ⟨hp,pu,ku⟩ := small_parameters hk
  change 0 < p at hp
  change K*p ≤ 11/2048 at ku
  have hK : 11 ≤ K := by dsimp [K]; exact_mod_cast hk
  have k0 : 0 ≤ K := by linarith only [hK]
  have lp : 693/1000 ≤ L := by dsimp [L]; linarith only [Real.log_two_gt_d9]
  have lu : L ≤ 694/1000 := by dsimp [L]; linarith only [Real.log_two_lt_d9]
  have l0 : 0 ≤ L := by linarith only [lp]
  have as := center_score_expansion k hk
  change |S-p^2*(-1/8+L/12+(1-L)*K/4+L^2*K^2/4)| ≤ 2*K^3*p^3 at as
  have att := mul_le_mul_of_nonneg_right ku (mul_nonneg (sq_nonneg K) (sq_nonneg p))
  have c0 := mul_le_mul_of_nonneg_right (pow_le_pow_left₀ (by norm_num : (0:ℝ) ≤ 11) hK 2) (sq_nonneg p)
  have c1 := mul_le_mul_of_nonneg_right hK (mul_nonneg k0 (sq_nonneg p))
  have lo := mul_le_mul_of_nonneg_right (pow_le_pow_left₀ (by norm_num : (0:ℝ) ≤ 693/1000) lp 2) (mul_nonneg (sq_nonneg K) (sq_nonneg p))
  have hi := mul_le_mul_of_nonneg_right (pow_le_pow_left₀ l0 lu 2) (mul_nonneg (sq_nonneg K) (sq_nonneg p))
  have linl := mul_le_mul_of_nonneg_right lu (mul_nonneg k0 (sq_nonneg p))
  have linu := mul_le_mul_of_nonneg_right lp (mul_nonneg k0 (sq_nonneg p))
  have d0 := mul_nonneg l0 (sq_nonneg p)
  have du := mul_le_mul_of_nonneg_right lu (sq_nonneg p)
  change (105/1000:ℝ)*K^2*p^2 < S ∧ S < (14/100:ℝ)*K^2*p^2
  constructor <;> nlinarith only [(abs_le.mp as).1,(abs_le.mp as).2,att,c0,c1,lo,hi,linl,linu,d0,du,
    sq_pos_of_pos hp,mul_nonneg k0 (sq_nonneg p)]

end SurveyPropagation.PointTrial
