module
public import SPAnalysis.Inverse
import all SPAnalysis.Inverse
public import SPAnalysis.Score
import all SPAnalysis.Score
@[expose] public section


noncomputable section
open MeasureTheory Set
open scoped BigOperators NNReal

namespace SurveyPropagation

private theorem halfpowers (n : ℕ) {z : ℝ} (low : 0 ≤ z) (up : z ≤ 1) :
    ((1+z)^(n+1)+(1-z)^(n+1))/2 ≤ 1+((2:ℝ)^n-1)*z^2 ∧
    ((1+z)^(n+1)-(1-z)^(n+1))/2 ≤ 2^n*z := by
  induction n with
  | zero => constructor <;> simp
  | succ n ih =>
    let a := ((1+z)^(n+1)+(1-z)^(n+1))/2
    let b := ((1+z)^(n+1)-(1-z)^(n+1))/2
    have ha : a ≤ 1+((2:ℝ)^n-1)*z^2 := ih.1
    have hb : b ≤ 2^n*z := ih.2
    have unit : z^2 ≤ 1 := pow_le_one₀ low up
    have two : 0 ≤ (2:ℝ)^n-1 := sub_nonneg.mpr (one_le_pow₀ (by norm_num))
    have hcap : a ≤ (2:ℝ)^n := by
      linarith only [ha,mul_le_mul_of_nonneg_left unit two]
    have bmul := mul_le_mul_of_nonneg_left hb low
    have amul := mul_le_mul_of_nonneg_left hcap low
    constructor
    · calc _ = a+z*b := by dsimp [a,b]; rw [pow_succ (1+z) (n+1),pow_succ (1-z) (n+1)]; ring
           _ ≤ _ := by rw [pow_succ (2:ℝ)]; nlinarith only [ha,bmul]
    · calc _ = b+z*a := by dsimp [a,b]; rw [pow_succ (1+z) (n+1),pow_succ (1-z) (n+1)]; ring
           _ ≤ _ := by rw [pow_succ (2:ℝ)]; linarith only [hb,amul]

private theorem sym_pow (n : ℕ) {z : ℝ} (l : -1 ≤ z) (r : z ≤ 1) :
    ((1+z)^(n+1)+(1-z)^(n+1))/2 ≤ 1+((2:ℝ)^n-1)*z^2 := by
  by_cases hz : 0 ≤ z
  · exact (halfpowers n hz r).1
  · convert (halfpowers n (z := -z) (by linarith) (by linarith)).1 using 1 <;> ring

private theorem root_le_ratio (a b : Factor) : (root a b : ℝ) ≤ (a:ℝ)/((a:ℝ)+(b:ℝ)) := by
  apply (div_le_div_iff₀ (normalizer_pos a b) (add_pos a.2.1 b.2.1)).mpr
  change (a:ℝ)*(1-b)*(a+b) ≤ (a:ℝ)*normalizer a b
  unfold normalizer
  nlinarith only [mul_nonneg a.2.1.le (sq_nonneg (b:ℝ))]

/-- Deterministic control for the first moment after averaging the two
orientations of a pair of Poisson sign fields. -/
theorem sum_roots_lower (a b : Factor) :
    1-((a:ℝ)+b)/4-(a:ℝ)*b/2 ≤ (root a b : ℝ)+(root b a : ℝ) := by
  have sym : normalizer b a = normalizer a b := by unfold normalizer; ring
  change _ ≤ (a:ℝ)*(1-b)/normalizer a b+(b:ℝ)*(1-a)/normalizer b a
  rw [sym,←add_div,le_div_iff₀ (normalizer_pos a b)]
  unfold normalizer
  have u := mul_nonneg a.2.1.le (sub_nonneg.mpr b.2.2)
  have v := mul_nonneg b.2.1.le (sub_nonneg.mpr a.2.2)
  nlinarith only [sq_nonneg ((a:ℝ)-b),mul_nonneg (mul_nonneg a.2.1.le b.2.1.le) (add_nonneg u v)]

def fieldSpread (a b : Factor) : ℝ := (((a:ℝ)-b)/(a+b))^2

theorem fieldSpread_mem (a b : Factor) : 0 ≤ fieldSpread a b ∧ fieldSpread a b ≤ 1 := by
  let z := ((a:ℝ)-b)/(a+b)
  have den := add_pos a.2.1 b.2.1
  have lo : -1 ≤ z := by dsimp [z]; apply (le_div_iff₀ den).mpr; linarith [a.2.1]
  have hi : z ≤ 1 := by dsimp [z]; apply (div_le_iff₀ den).mpr; linarith [b.2.1]
  exact ⟨sq_nonneg z,by change z^2 ≤ 1; nlinarith only [mul_nonneg (sub_nonneg.mpr hi) (show 0 ≤ z+1 by linarith only [lo])]⟩

/-- The squared normalized difference of the two sign factors bounds
all ordinary moments at once. -/
theorem sum_root_powers_spread (n : ℕ) (a b : Factor) :
    ((root a b : ℝ)^(n+1)+(root b a : ℝ)^(n+1))/2 ≤
      (1/2:ℝ)^(n+1)+(1/2-(1/2:ℝ)^(n+1))*fieldSpread a b := by
  let z : ℝ := ((a:ℝ)-b)/(a+b)
  have denom := add_pos a.2.1 b.2.1
  have lo : -1 ≤ z := by dsimp [z]; apply (le_div_iff₀ denom).mpr; linarith [a.2.1]
  have hi : z ≤ 1 := by dsimp [z]; apply (div_le_iff₀ denom).mpr; linarith [b.2.1]
  have za : (a:ℝ)/(a+b) = (1+z)*(1/2) := by dsimp [z]; field_simp [denom.ne']; ring
  have zb : (b:ℝ)/(b+a) = (1-z)*(1/2) := by
    rw [add_comm (b:ℝ)]; dsimp [z]; field_simp [denom.ne']; ring
  have pa := pow_le_pow_left₀ (root a b).2.1 (root_le_ratio a b) (n+1)
  have pb := pow_le_pow_left₀ (root b a).2.1 (root_le_ratio b a) (n+1)
  rw [za,mul_pow] at pa
  rw [zb,mul_pow] at pb
  let c := (1/2:ℝ)^(n+1)
  have coeff : c*(2:ℝ)^n=1/2 := by
    dsimp [c]; rw [pow_succ]; calc _ = ((1/2:ℝ)^n * 2^n)*(1/2) := by ring
                                    _ = _ := by rw [←mul_pow]; norm_num
  have hc : 0 ≤ c := by dsimp [c]; positivity
  have major := mul_le_mul_of_nonneg_right (sym_pow n lo hi) hc
  change _ ≤ (1+z)^(n+1)*c at pa
  change _ ≤ (1-z)^(n+1)*c at pb
  change _ ≤ c+(1/2-c)*z^2
  nlinarith only [pa,pb,major,congrArg (fun t : ℝ => t*z^2) coeff]

/-- Every positive moment of the two oriented outputs is bounded by one
quantity involving the ratio of the two sign factors. -/
theorem sum_root_powers_upper (n : ℕ) (a b : Factor) :
    ((root a b : ℝ)^(n+1)+(root b a : ℝ)^(n+1))/2 ≤
      (1/2:ℝ)^(n+1)+(1/2-(1/2:ℝ)^(n+1))*(((a:ℝ)*((b:ℝ)⁻¹)+(b:ℝ)*((a:ℝ)⁻¹)-2)/4) := by
  let z : ℝ := ((a:ℝ)-b)/(a+b)
  let c := (1/2:ℝ)^(n+1)
  have denom := add_pos a.2.1 b.2.1
  have cmax : c ≤ 1/2 := by
    simpa only [pow_one] using pow_le_pow_of_le_one (by norm_num : (0:ℝ) ≤ 1/2) (by norm_num) (Nat.succ_pos n)
  have spread : z^2 ≤ ((a:ℝ)*((b:ℝ)⁻¹)+(b:ℝ)*((a:ℝ)⁻¹)-2)/4 := by
    change (((a:ℝ)-b)/(a+b))^2 ≤ _
    field_simp [a.2.1.ne',b.2.1.ne',denom.ne']
    apply (le_div_iff₀ (mul_pos a.2.1 b.2.1)).mpr
    -- Clearing the positive denominators leaves (a-b)^4 ≥ 0.
    nlinarith only [sq_nonneg (((a:ℝ)-b)^2)]
  exact (sum_root_powers_spread n a b).trans
    (add_le_add_left (mul_le_mul_of_nonneg_left spread (sub_nonneg.mpr cmax)) _)

private def rootPower (h : ℕ) (ab : Factor × Factor) : ℝ := (root ab.1 ab.2 : ℝ)^h

private theorem integrable_factor (ν : ProbabilityMeasure Factor) :
    Integrable (fun a : Factor => (a:ℝ)) (ν : Measure Factor) :=
  (integrable_const (μ := (ν : Measure Factor)) (1:ℝ)).mono' measurable_subtype_coe.aestronglyMeasurable
    (ae_of_all _ fun a => by rw [Real.norm_eq_abs,abs_of_pos a.2.1]; exact a.2.2)

private theorem integrable_root_power (ν : ProbabilityMeasure Factor) (h : ℕ) :
    Integrable (rootPower h) ((ν : Measure Factor).prod ν) := by
  have meas : Measurable (rootPower h) := (measurable_subtype_coe.comp measurable_root).pow_const _
  apply (integrable_const (μ := (ν : Measure Factor).prod ν) (1:ℝ)).mono' meas.aestronglyMeasurable
  exact ae_of_all _ fun ab => by
    change ‖(root ab.1 ab.2 : ℝ)^h‖ ≤ 1
    rw [Real.norm_eq_abs,abs_of_nonneg (pow_nonneg (root ab.1 ab.2).2.1 h)]
    exact pow_le_one₀ (root ab.1 ab.2).2.1 (root ab.1 ab.2).2.2.le

private theorem integral_root_power (k : ℕ) (hk : 2 < k) (α : ℝ≥0) (x : Law) (h : ℕ) :
    let ν := signLaw (countRate k α) (productLaw (k-1) (by omega) x)
    (∫ ab, rootPower h ab ∂(ν : Measure Factor).prod ν) = moment (update k hk α x) h := by
  simp only [moment,update,ProbabilityMeasure.toMeasure_map,
    integral_map measurable_root.aemeasurable (show AEStronglyMeasurable (fun r : Message => (r:ℝ)^h) _ by fun_prop)]
  rfl

theorem integrable_fieldSpread (μ : ProbabilityMeasure (Factor × Factor)) :
    Integrable (fun ab : Factor × Factor => fieldSpread ab.1 ab.2) (μ : Measure (Factor × Factor)) := by
  apply (integrable_const (μ := (μ : Measure (Factor × Factor))) (1:ℝ)).mono'
  · exact (show Measurable (fun ab : Factor × Factor => fieldSpread ab.1 ab.2) by unfold fieldSpread; fun_prop).aestronglyMeasurable
  · exact ae_of_all _ fun ab => by rw [Real.norm_eq_abs,abs_of_nonneg (fieldSpread_mem _ _).1]; exact (fieldSpread_mem _ _).2

/-- The genuine update bound with the unrelaxed field spread. -/
theorem update_moment_spread (k : ℕ) (hk : 2 < k) (α : ℝ≥0) (x : Law) (n : ℕ) :
    let c := (1/2:ℝ)^(n+1)
    moment (update k hk α x) (n+1) ≤ c+(1/2-c)*
      ∫ ab, fieldSpread ab.1 ab.2 ∂(fields k hk α x : Measure (Factor × Factor)) := by
  let ν := signLaw (countRate k α) (productLaw (k-1) (by omega) x)
  let μ := (ν : Measure Factor).prod (ν : Measure Factor)
  let c := (1/2:ℝ)^(n+1)
  let f (ab : Factor × Factor) := fieldSpread ab.1 ab.2
  have ir : Integrable f μ := integrable_fieldSpread (fields k hk α x)
  have ip := integrable_root_power ν (n+1)
  have cmp := integral_mono ((ip.add ip.swap).div_const 2) ((integrable_const c).add (ir.const_mul (1/2-c)))
    (fun ab => sum_root_powers_spread n ab.1 ab.2)
  change (∫ ab, (rootPower (n+1) ab+rootPower (n+1) ab.swap)/2 ∂μ) ≤ ∫ ab, c+(1/2-c)*f ab ∂μ at cmp
  have ip' : Integrable (fun ab : Factor × Factor => rootPower (n+1) ab.swap) μ := ip.swap
  rw [integral_div,integral_add (f := rootPower (n+1)) ip ip',
    integral_add (f := fun _ => c) (g := fun ab => (1/2-c)*f ab) (integrable_const c) (ir.const_mul _),
    integral_const_mul,integral_const,measureReal_univ_eq_one,one_smul] at cmp
  dsimp only [μ] at cmp
  rw [integral_prod_swap,integral_root_power k hk α x (n+1)] at cmp
  change moment (update k hk α x) (n+1) ≤ c+(1/2-c)*(∫ ab, f ab ∂(ν : Measure Factor).prod ν)
  linarith only [cmp]

/-- The true first moment of an updated law, controlled by the expected
no-warning factor on one sign. -/
theorem update_mean_lower (k : ℕ) (hk : 2 < k) (α : ℝ≥0) (x : Law) :
    let u := Real.exp (-(countRate k α : ℝ)*(moment x 1)^(k-1))
    (1-(u+u^2)/2)/2 ≤ moment (update k hk α x) 1 := by
  let w := productLaw (k-1) (by omega) x
  let ν := signLaw (countRate k α) w
  let μ := (ν : Measure Factor).prod (ν : Measure Factor)
  let A : Factor → ℝ := Subtype.val
  let A₀ (ab : Factor × Factor) := A ab.1
  let A₁ (ab : Factor × Factor) := A ab.2
  have ia := integrable_factor ν
  have ip := integrable_root_power ν 1
  have left : Integrable (fun ab => 1-(A₀ ab+A₁ ab)/4-A₀ ab*A₁ ab/2) μ :=
    ((integrable_const 1).sub (((ia.comp_fst _).add (ia.comp_snd _)).div_const 4)).sub ((ia.mul_prod ia).div_const 2)
  have right := ip.add ip.swap
  have cmp := integral_mono left right (fun ab => by
    change 1-((ab.1:ℝ)+ab.2)/4-(ab.1:ℝ)*ab.2/2 ≤ (root ab.1 ab.2:ℝ)^1+(root ab.2 ab.1:ℝ)^1
    simpa only [pow_one] using sum_roots_lower ab.1 ab.2)
  have mean : (∫ a, A a ∂(ν : Measure Factor)) = Real.exp (-(countRate k α : ℝ)*(moment x 1)^(k-1)) := by
    simpa only [A,ν,w,productLaw_moment] using sign_mean (countRate k α) w
  have prod := integral_prod_mul (μ := (ν : Measure Factor)) (ν := (ν : Measure Factor)) A A
  have first := integral_fun_fst (μ := (ν : Measure Factor)) (ν := (ν : Measure Factor)) A
  have second := integral_fun_snd (μ := (ν : Measure Factor)) (ν := (ν : Measure Factor)) A
  simp only [measureReal_univ_eq_one,one_smul] at first second
  change (∫ ab, 1-(A₀ ab+A₁ ab)/4-A₀ ab*A₁ ab/2 ∂μ) ≤
    ∫ ab, rootPower 1 ab + rootPower 1 ab.swap ∂μ at cmp
  have i₀ : Integrable A₀ μ := ia.comp_fst _
  have i₁ : Integrable A₁ μ := ia.comp_snd _
  have i₂ : Integrable (fun ab => A₀ ab * A₁ ab) μ := ia.mul_prod ia
  have i₃ : Integrable (fun ab => rootPower 1 ab.swap) μ := ip.swap
  rw [integral_sub (f := fun ab => 1-(A₀ ab+A₁ ab)/4) (g := fun ab => A₀ ab*A₁ ab/2)
        ((integrable_const 1).sub ((i₀.add i₁).div_const 4)) (i₂.div_const 2),
      integral_sub (f := fun _ => (1:ℝ)) (g := fun ab => (A₀ ab+A₁ ab)/4)
        (integrable_const 1) ((i₀.add i₁).div_const 4),
      integral_div,integral_div,integral_add i₀ i₁,integral_add (f := rootPower 1) ip i₃,
      integral_const,measureReal_univ_eq_one,one_smul] at cmp
  dsimp only [A₀,A₁,μ] at cmp
  rw [prod,first,second,integral_prod_swap,mean,integral_root_power k hk α x 1] at cmp
  dsimp only
  linarith only [cmp]

/-- The expected ratio of two independent sign factors is exactly the
exponential of the warning tail in the inverse-moment formula. -/
theorem ratio_transform (k : ℕ) (hk : 2 < k) (α : ℝ≥0) (x : Law) (fin : finiteInverse x) :
    let ν := signLaw (countRate k α) (productLaw (k-1) (by omega) x)
    (∫ ab : Factor × Factor, (ab.1:ℝ)*(ab.2:ℝ)⁻¹ ∂(ν : Measure Factor).prod ν) =
      Real.exp ((countRate k α : ℝ)*(∑' j : ℕ, (moment x (j+2))^(k-1))) := by
  let w := productLaw (k-1) (by omega) x
  let rate := countRate k α
  let ν := signLaw rate w
  change (∫ ab : Factor × Factor, (ab.1:ℝ)*(ab.2:ℝ)⁻¹ ∂(ν : Measure Factor).prod ν) = _
  rw [integral_prod_mul (fun a : Factor => (a:ℝ)) (fun b : Factor => (b:ℝ)⁻¹),
    sign_mean rate w,(sign_inverse rate w (finiteInverse_productLaw _ _ x fin)).2,←Real.exp_add]
  have eqn := (warning_tail (k-1) (by omega) x fin).tsum_eq
  rw [eqn]
  congr 1; dsimp only [ν,rate,w]; ring

/-- A bound on the full output moment profile of the Poisson SP update,
valid for any input with a finite inverse moment. -/
theorem update_power_upper (k : ℕ) (hk : 2 < k) (α : ℝ≥0) (x : Law) (fin : finiteInverse x) (n : ℕ) :
    let s := (countRate k α : ℝ)*∑' j : ℕ, (moment x (j+2))^(k-1)
    let c := (1/2:ℝ)^(n+1)
    moment (update k hk α x) (n+1) ≤ c+(1/2-c)*((Real.exp s-1)/2) := by
  let w := productLaw (k-1) (by omega) x
  let ν := signLaw (countRate k α) w
  let μ := (ν : Measure Factor).prod (ν : Measure Factor)
  let f (ab : Factor × Factor) := (ab.1:ℝ)*(ab.2:ℝ)⁻¹
  let c := (1/2:ℝ)^(n+1)
  have ir : Integrable f μ := (integrable_factor ν).mul_prod (sign_inverse _ _ (finiteInverse_productLaw _ _ x fin)).1
  have ip := integrable_root_power ν (n+1)
  have cmp := integral_mono ((ip.add ip.swap).div_const 2)
    ((integrable_const c).add ((((ir.add ir.swap).sub (integrable_const 2)).div_const 4).const_mul (1/2-c)))
    (fun ab => sum_root_powers_upper n ab.1 ab.2)
  change (∫ ab, (rootPower (n+1) ab+rootPower (n+1) ab.swap)/2 ∂μ) ≤
    ∫ ab, c+(1/2-c)*((f ab+f ab.swap-2)/4) ∂μ at cmp
  have i₁ : Integrable (fun ab : Factor × Factor => rootPower (n+1) ab.swap) μ := ip.swap
  have i₂ : Integrable (fun ab : Factor × Factor => f ab.swap) μ := ir.swap
  have i₃ : Integrable (fun ab => (f ab+f ab.swap-2)/4) μ := ((ir.add i₂).sub (integrable_const 2)).div_const 4
  rw [integral_div,integral_add (f := rootPower (n+1)) ip i₁,
    integral_add (f := fun _ => c) (g := fun ab => (1/2-c)*((f ab+f ab.swap-2)/4))
      (integrable_const c) (i₃.const_mul _),integral_const_mul,integral_div,
    integral_sub (f := fun ab => f ab+f ab.swap) (g := fun _ => (2:ℝ)) (ir.add i₂) (integrable_const 2),
    integral_add ir i₂] at cmp
  simp only [integral_const,measureReal_univ_eq_one,one_smul] at cmp
  dsimp only [μ] at cmp
  rw [integral_prod_swap,integral_prod_swap,integral_root_power k hk α x (n+1)] at cmp
  change _ ≤ c+(1/2-c)*((Real.exp _ - 1)/2)
  have ratio := ratio_transform k hk α x fin
  change (∫ ab, f ab ∂(ν : Measure Factor).prod ν) = _ at ratio
  rw [ratio] at cmp
  linarith only [cmp]

end SurveyPropagation
