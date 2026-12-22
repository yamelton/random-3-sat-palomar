module
public import SPAnalysis.DensityDerivative
import all SPAnalysis.DensityDerivative
public import SPAnalysis.Metric
import all SPAnalysis.Metric
public import SPAnalysis.Selection
import all SPAnalysis.Selection
public import SPAnalysis.Common
import all SPAnalysis.Common
public import Mathlib.Tactic.Linarith
public import Mathlib.Analysis.Normed.Group.Tannery
@[expose] public section


noncomputable section
open MeasureTheory Set Filter
open scoped BigOperators NNReal ENNReal Topology

namespace SurveyPropagation

/-- The tangent error at `b` of the function `s ↦ s^k`. -/
def powerGap (k : ℕ) (a b : ℝ) : ℝ := a^k - b^k - k*b^(k-1)*(a-b)

private theorem powerGap_step (n : ℕ) (a b : ℝ) :
    powerGap (n+2) a b = a*powerGap (n+1) a b + (n+1:ℕ)*b^n*(a-b)^2 := by
  simp only [powerGap, show n+2-1=n+1 by omega, Nat.add_sub_cancel,
    Nat.cast_add, Nat.cast_one, Nat.cast_ofNat, pow_succ]
  ring

theorem powerGap_nonneg (k : ℕ) {a b : ℝ} (ha : 0 ≤ a) (hb : 0 ≤ b) :
    0 ≤ powerGap k a b := by
  cases k with
  | zero => simp [powerGap]
  | succ n =>
    induction n with
    | zero => simp [powerGap]
    | succ n ih =>
      rw [powerGap_step]
      positivity

theorem powerGap_pos {k : ℕ} (hk : 2 ≤ k) {a b : ℝ} (ha : 0 ≤ a) (hb : 0 ≤ b)
    (different : a ≠ b) : 0 < powerGap k a b := by
  obtain ⟨n,rfl⟩ := Nat.exists_eq_add_of_le hk
  clear hk
  rw [Nat.add_comm 2]
  induction n with
  | zero =>
    convert sq_pos_of_ne_zero (sub_ne_zero.mpr different) using 1
    norm_num [powerGap]
    ring
  | succ n ih =>
    rw [powerGap_step]
    rcases ha.eq_or_lt with h|h
    · subst a
      have : 0 < b := lt_of_le_of_ne hb different
      rw [zero_mul,zero_add]
      exact mul_pos (mul_pos (by positivity) (pow_pos this _)) (sq_pos_of_ne_zero (sub_ne_zero.mpr different))
    · exact add_pos_of_pos_of_nonneg (mul_pos h ih) (by positivity)

/-- Uniform Taylor bound on [0,u] with the exact quadratic coefficient. -/
theorem powerGap_le_quadratic (n : ℕ) {a b u : ℝ}
    (ha : 0 ≤ a) (hb : 0 ≤ b) (au : a ≤ u) (bu : b ≤ u) :
    powerGap (n+2) a b ≤ ((n+2:ℕ):ℝ)*((n+1:ℕ):ℝ)/2*u^n*(a-b)^2 := by
  have hu : 0 ≤ u := ha.trans au
  induction n with
  | zero =>
    norm_num [powerGap]
    linarith only [show a^2-b^2-2*b*(a-b)=(a-b)^2 by ring]
  | succ n ih =>
    rw [powerGap_step]
    have h₁ := mul_le_mul au ih (powerGap_nonneg _ ha hb) hu
    have h₂ := pow_le_pow_left₀ hb bu (n+1)
    have h₃ := mul_le_mul_of_nonneg_right
      (mul_le_mul_of_nonneg_left h₂ (show 0 ≤ ((n+1+1:ℕ):ℝ) by positivity))
      (sq_nonneg (a-b))
    refine (add_le_add h₁ h₃).trans_eq ?_
    push_cast
    rw [pow_succ]
    ring

/-- Compare two genuine messages by the strictly convex coordinate gaps. -/
def momentGap (k : ℕ) (y x : Law) (j : ℕ) : ℝ :=
  powerGap k (moment y (j+1)) (moment x (j+1)) / (j+1:ℕ)

private theorem moment_le_unit (x : Law) (h : ℕ) : moment x h ≤ 1 := by
  simpa only [integral_const,probReal_univ,one_smul,moment] using
    integral_mono (integrable_monomial x h) (integrable_const (μ := (x : Measure Message)) (1:ℝ))
      (fun r => pow_le_one₀ r.2.1 r.2.2.le)

theorem momentGap_summable (k : ℕ) (hk : 2 ≤ k) (y x : Law)
    (hy : finiteInverse y) (hx : finiteInverse x) : Summable (momentGap k y x) := by
  let Y := fun j : ℕ => moment y (j+1)/(j+1:ℕ)
  let X := fun j : ℕ => moment x (j+1)/(j+1:ℕ)
  have maj := (hasSum_logCost y hy).summable.add ((hasSum_logCost x hx).summable.mul_left (k:ℝ))
  apply Summable.of_nonneg_of_le (fun j => div_nonneg (powerGap_nonneg k (moment_nonneg _ _) (moment_nonneg _ _)) (by positivity)) _ maj
  intro j
  let a := moment y (j+1)
  let b := moment x (j+1)
  have ha := moment_nonneg y (j+1)
  have hb := moment_nonneg x (j+1)
  have ub := moment_le_unit x (j+1)
  have ua := moment_le_unit y (j+1)
  change powerGap k a b / (j+1:ℕ) ≤ a/(j+1:ℕ) + k*(b/(j+1:ℕ))
  rw [mul_div_assoc',← add_div]
  apply div_le_div_of_nonneg_right _ (by positivity)
  have aPow : a^k ≤ a := by
    simpa only [pow_one] using pow_le_pow_of_le_one ha ua (show 1 ≤ k by omega)
  have bPow : b^(k-1) ≤ 1 := pow_le_one₀ hb ub
  have kp : (0:ℝ) ≤ k := Nat.cast_nonneg _
  have hp := mul_nonneg (mul_nonneg kp (pow_nonneg hb (k-1))) ha
  have lower := mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right bPow hb) kp
  unfold powerGap
  nlinarith only [hp,lower,aPow,pow_nonneg hb k]

theorem momentGap_sum_pos {k : ℕ} (hk : 2 ≤ k) {y x : Law}
    (hy : finiteInverse y) (hx : finiteInverse x) (hne : y ≠ x) :
    0 < ∑' j, momentGap k y x j := by
  have exists_j : ∃ j, moment y (j+1) ≠ moment x (j+1) := by
    by_contra! h
    apply hne
    apply law_eq_of_moments
    intro n
    cases n with
    | zero => simp [moment]
    | succ n => exact h n
  obtain ⟨j,hj⟩ := exists_j
  have hpos : 0 < momentGap k y x j :=
    div_pos (powerGap_pos hk (moment_nonneg _ _) (moment_nonneg _ _) hj) (by positivity)
  exact hpos.trans_le ((momentGap_summable k hk y x hy hx).le_tsum j
    (fun i _ => div_nonneg (powerGap_nonneg k (moment_nonneg _ _) (moment_nonneg _ _)) (by positivity)))

/-- Product of the two sign attenuation factors when joining independent halves. -/
def jointFactor (a c : Factor) : Factor :=
  ⟨a.1*c.1,mul_pos a.2.1 c.2.1,mul_le_one₀ a.2.2 c.2.1.le c.2.2⟩

def crossMass (x y : Factor × Factor) : ℝ :=
  (root x.1 x.2 : ℝ)*(root y.2 y.1 : ℝ) + (root x.2 x.1 : ℝ)*(root y.1 y.2 : ℝ)

theorem split_normalizer (a b c d : Factor) :
    normalizer (jointFactor a c) (jointFactor b d) =
      normalizer a b * normalizer c d * (1 - crossMass (a,b) (c,d)) := by
  have sym (u v : Factor) : normalizer u v = normalizer v u := by unfold normalizer; ring
  dsimp only [crossMass,root,Prod.fst,Prod.snd]
  rw [sym d c,sym b a]
  field_simp [(normalizer_pos a b).ne',(normalizer_pos c d).ne']
  simp [normalizer,jointFactor]
  ring

theorem cross_nonneg (x y : Factor × Factor) : 0 ≤ crossMass x y :=
  add_nonneg (mul_nonneg (root _ _).2.1 (root _ _).2.1) (mul_nonneg (root _ _).2.1 (root _ _).2.1)

theorem cross_complement (x y : Factor × Factor) :
    1 - crossMass x y = normalizer (jointFactor x.1 y.1) (jointFactor x.2 y.2) /
      (normalizer x.1 x.2 * normalizer y.1 y.2) := by
  rw [eq_div_iff (mul_pos (normalizer_pos _ _) (normalizer_pos _ _)).ne', mul_comm,
      ←split_normalizer]

def crossWarning (x y : Factor × Factor) : Message :=
  ⟨crossMass x y,cross_nonneg x y,sub_pos.mp
    ((cross_complement x y).symm ▸ div_pos (normalizer_pos _ _) (mul_pos (normalizer_pos _ _) (normalizer_pos _ _)))⟩

@[fun_prop] theorem measurable_crossWarning :
    Measurable (fun xy : (Factor × Factor) × (Factor × Factor) => crossWarning xy.1 xy.2) := by
  apply Measurable.subtype_mk
  change Measurable (fun xy : (Factor × Factor) × (Factor × Factor) =>
    (root xy.1.1 xy.1.2 : ℝ) * (root xy.2.2 xy.2.1 : ℝ) +
    (root xy.1.2 xy.1.1 : ℝ) * (root xy.2.1 xy.2.2 : ℝ))
  have h : Measurable fun z : Factor × Factor => (root z.1 z.2 : ℝ) :=
    measurable_subtype_coe.comp measurable_root
  exact ((h.comp measurable_fst).mul (h.comp (measurable_swap.comp measurable_snd))).add
    ((h.comp (measurable_swap.comp measurable_fst)).mul (h.comp measurable_snd))

theorem split_site_cost (x y : Factor × Factor) :
    siteCost (jointFactor x.1 y.1) (jointFactor x.2 y.2) =
      siteCost x.1 x.2 + siteCost y.1 y.2 + logCost (crossWarning x y) := by
  have hp := sub_pos.mpr (crossWarning x y).2.2
  change 0 < 1-crossMass x y at hp
  unfold siteCost logCost
  change -Real.log _ = _ + -Real.log (1-crossMass x y)
  rw [split_normalizer,Real.log_mul (mul_pos (normalizer_pos _ _) (normalizer_pos _ _)).ne' hp.ne',
      Real.log_mul (normalizer_pos _ _).ne' (normalizer_pos _ _).ne']
  ring

private theorem cross_inverse_le (x y : Factor × Factor) :
    (1-(crossWarning x y : ℝ))⁻¹ ≤ (x.1 : ℝ)⁻¹*(y.1 : ℝ)⁻¹ := by
  have unit (a b : Factor) : normalizer a b ≤ 1 := by
    unfold normalizer
    nlinarith only [mul_nonneg (sub_nonneg.mpr a.2.2) (sub_nonneg.mpr b.2.2)]
  have first (a b : Factor) : (a:ℝ) ≤ normalizer a b := by
    unfold normalizer
    nlinarith only [mul_nonneg (sub_nonneg.mpr a.2.2) b.2.1.le]
  change (1-crossMass x y)⁻¹ ≤ _
  rw [cross_complement,inv_div,←mul_inv]
  apply (div_le_iff₀ (normalizer_pos _ _)).2
  rw [inv_mul_eq_div]
  apply (le_div_iff₀ (mul_pos x.1.2.1 y.1.2.1)).2
  change normalizer x.1 x.2 * normalizer y.1 y.2 * ((x.1:ℝ)*(y.1:ℝ)) ≤ _
  exact (mul_le_of_le_one_left (mul_pos x.1.2.1 y.1.2.1).le
    ((mul_le_one₀ (unit _ _) (normalizer_pos _ _).le (unit _ _)))).trans (first (jointFactor x.1 y.1) (jointFactor x.2 y.2))

/-- Kernel on two independent pairs of sign fields in the midpoint proof. -/
def crossLaw (μ ν : ProbabilityMeasure (Factor × Factor)) : Law :=
  (μ.prod ν).map (fun x => crossWarning x.1 x.2)

theorem cross_inverse_finite (μ ν : ProbabilityMeasure (Factor × Factor))
    (hm : Integrable (fun x : Factor × Factor => (x.1:ℝ)⁻¹) (μ : Measure _))
    (hn : Integrable (fun x : Factor × Factor => (x.1:ℝ)⁻¹) (ν : Measure _)) :
    finiteInverse (crossLaw μ ν) := by
  let f (r : Message) := (1-(r:ℝ))⁻¹
  have hf : Measurable f := by unfold f; fun_prop
  change Integrable f (Measure.map _ ((μ : Measure (Factor × Factor)).prod (ν : Measure (Factor × Factor))))
  rw [integrable_map_measure hf.aestronglyMeasurable measurable_crossWarning.aemeasurable]
  apply (hm.mul_prod hn).mono' (hf.comp measurable_crossWarning).aestronglyMeasurable
  apply ae_of_all
  intro z
  change ‖(1-(crossWarning z.1 z.2:ℝ))⁻¹‖ ≤ _
  rw [Real.norm_eq_abs,abs_of_pos (inv_pos.mpr (sub_pos.mpr (crossWarning z.1 z.2).2.2))]
  exact cross_inverse_le z.1 z.2

def rootMonomial (i j : ℕ) (a : Factor × Factor) : ℝ :=
  (root a.1 a.2 : ℝ)^i*(root a.2 a.1 : ℝ)^j

def rootMixedMoment (μ : ProbabilityMeasure Factor) (i j : ℕ) : ℝ :=
  ∫ a, rootMonomial i j a ∂(μ : Measure Factor).prod μ

private theorem symmetric_root_moment (μ : ProbabilityMeasure Factor) (i j : ℕ) :
    rootMixedMoment μ i j = rootMixedMoment μ j i := by
  have eqn (a : Factor × Factor) : rootMonomial i j a = rootMonomial j i a.swap := mul_comm _ _
  unfold rootMixedMoment
  simp_rw [eqn]
  exact integral_prod_swap (μ := (μ : Measure Factor)) (ν := (μ : Measure Factor)) (rootMonomial j i)

private theorem integrable_rootMonomial (μ : ProbabilityMeasure Factor) (i j : ℕ) :
    Integrable (rootMonomial i j) ((μ : Measure Factor).prod μ) := by
  have h : Measurable fun a : Factor × Factor => (root a.1 a.2 : ℝ) := measurable_subtype_coe.comp measurable_root
  apply (integrable_const (μ := (μ : Measure Factor).prod μ) (1:ℝ)).mono'
    (((h.pow_const _).mul ((h.comp measurable_swap).pow_const _)).aestronglyMeasurable)
  apply ae_of_all
  intro a
  change ‖(root a.1 a.2 : ℝ)^i * (root a.2 a.1 : ℝ)^j‖ ≤ 1
  rw [Real.norm_eq_abs,abs_of_nonneg (mul_nonneg (pow_nonneg (root _ _).2.1 _) (pow_nonneg (root _ _).2.1 _))]
  exact mul_le_one₀ (pow_le_one₀ (root _ _).2.1 (root _ _).2.2.le) (pow_nonneg (root _ _).2.1 _)
    (pow_le_one₀ (root _ _).2.1 (root _ _).2.2.le)

/-- At every order the cross-conflict moment is a Gram kernel on the two
one-sign field laws. The mixed moments use both signs of one half. -/
theorem split_moment (μ ν : ProbabilityMeasure Factor) (n : ℕ) :
    moment (crossLaw (μ.prod μ) (ν.prod ν)) n =
    ∑ i ∈ Finset.range (n+1), (n.choose i:ℝ) * rootMixedMoment μ i (n-i) * rootMixedMoment ν i (n-i) := by
  let M : Measure (Factor × Factor) := (μ : Measure Factor).prod (μ : Measure Factor)
  let N : Measure (Factor × Factor) := (ν : Measure Factor).prod (ν : Measure Factor)
  let f (i : ℕ) (z : (Factor × Factor) × (Factor × Factor)) :=
    (n.choose i : ℝ) * (rootMonomial i (n-i) z.1 * rootMonomial (n-i) i z.2)
  have pt (z : (Factor × Factor) × (Factor × Factor)) :
      (crossWarning z.1 z.2 : ℝ)^n = ∑ i ∈ Finset.range (n+1), f i z := by
    change (_ + _)^n=_
    rw [add_pow]
    apply Finset.sum_congr rfl
    intro i _
    dsimp [f,rootMonomial]; rw [mul_pow,mul_pow]; ring
  unfold moment crossLaw
  rw [ProbabilityMeasure.toMeasure_map, integral_map measurable_crossWarning.aemeasurable
    (by fun_prop : AEStronglyMeasurable (fun r : Message => (r:ℝ)^n) _)]
  change (∫ z, (crossWarning z.1 z.2 : ℝ)^n ∂M.prod N) = _
  simp_rw [pt]
  rw [integral_finset_sum _ (fun i _ => ((integrable_rootMonomial μ i (n-i)).mul_prod
    (integrable_rootMonomial ν (n-i) i)).const_mul (n.choose i:ℝ))]
  apply Finset.sum_congr rfl
  intro i _
  rw [integral_const_mul,integral_prod_mul]
  change _ * (rootMixedMoment μ i _ * rootMixedMoment ν (n-i) i) = _
  rw [symmetric_root_moment ν (n-i) i]
  ring

theorem split_moment_difference (μ ν : ProbabilityMeasure Factor) (n : ℕ) :
    moment (crossLaw (μ.prod μ) (μ.prod μ)) n + moment (crossLaw (ν.prod ν) (ν.prod ν)) n -
    2 * moment (crossLaw (μ.prod μ) (ν.prod ν)) n =
    ∑ i ∈ Finset.range (n+1), (n.choose i:ℝ) * (rootMixedMoment μ i (n-i) - rootMixedMoment ν i (n-i))^2 := by
  rw [split_moment,split_moment,split_moment,Finset.mul_sum,←Finset.sum_add_distrib,←Finset.sum_sub_distrib]
  exact Finset.sum_congr rfl (fun _ _ => by ring)

def joinedSite (μ ν : ProbabilityMeasure Factor) : ℝ :=
  ∫ z : (Factor × Factor) × (Factor × Factor),
    siteCost (jointFactor z.1.1 z.2.1) (jointFactor z.1.2 z.2.2)
    ∂((μ : Measure Factor).prod μ).prod ((ν : Measure Factor).prod ν)

def halfCost (μ : ProbabilityMeasure Factor) : ℝ :=
  ∫ z : Factor × Factor, siteCost z.1 z.2 ∂(μ : Measure Factor).prod μ

private theorem integrable_halfCost (μ : ProbabilityMeasure Factor) (hi : Integrable (fun a : Factor => (a:ℝ)⁻¹) (μ : Measure _)) :
    Integrable (fun z : Factor × Factor => siteCost z.1 z.2) ((μ : Measure Factor).prod μ) := by
  apply (hi.comp_fst (μ : Measure Factor)).mono' (by apply Measurable.aestronglyMeasurable; unfold siteCost normalizer; fun_prop)
  apply ae_of_all
  intro z
  have one : normalizer z.1 z.2 ≤ 1 := by
    unfold normalizer
    nlinarith only [mul_nonneg (sub_nonneg.mpr z.1.2.2) (sub_nonneg.mpr z.2.2.2)]
  have low : (z.1:ℝ) ≤ normalizer z.1 z.2 := by
    unfold normalizer
    nlinarith only [mul_nonneg z.2.2.1.le (sub_nonneg.mpr z.1.2.2)]
  unfold siteCost
  rw [Real.norm_eq_abs,abs_of_nonneg (neg_nonneg.mpr (Real.log_nonpos (normalizer_pos _ _).le one)),←Real.log_inv]
  have p := normalizer_pos z.1 z.2
  exact (Real.log_le_sub_one_of_pos (inv_pos.mpr p)).trans ((sub_le_self _ zero_le_one).trans ((inv_le_inv₀ p z.1.2.1).mpr low))

private theorem split_joined (μ ν : ProbabilityMeasure Factor)
    (hm : Integrable (fun a : Factor => (a:ℝ)⁻¹) (μ : Measure _))
    (hn : Integrable (fun a : Factor => (a:ℝ)⁻¹) (ν : Measure _)) :
    joinedSite μ ν = halfCost μ + halfCost ν +
      ∫ r, logCost r ∂(crossLaw (μ.prod μ) (ν.prod ν) : Measure Message) := by
  let M : Measure (Factor × Factor) := (μ : Measure Factor).prod (μ : Measure Factor)
  let N : Measure (Factor × Factor) := (ν : Measure Factor).prod (ν : Measure Factor)
  let u (z : (Factor × Factor) × (Factor × Factor)) := siteCost z.1.1 z.1.2
  let v (z : (Factor × Factor) × (Factor × Factor)) := siteCost z.2.1 z.2.2
  have h₁ : Integrable u (M.prod N) := (integrable_halfCost μ hm).comp_fst N
  have h₂ : Integrable v (M.prod N) := (integrable_halfCost ν hn).comp_snd M
  have hl : Measurable logCost := by unfold logCost; fun_prop
  have hc := admissible_of_finiteInverse _ (cross_inverse_finite (μ.prod μ) (ν.prod ν)
    (hm.comp_fst (μ : Measure Factor)) (hn.comp_fst (ν : Measure Factor)))
  change Integrable logCost (Measure.map _ (M.prod N)) at hc
  rw [integrable_map_measure hl.aestronglyMeasurable measurable_crossWarning.aemeasurable] at hc
  unfold joinedSite
  simp_rw [split_site_cost]
  change (∫ z, (u+v) z + (logCost ∘ fun xy => crossWarning xy.1 xy.2) z ∂M.prod N) = _
  rw [integral_add (h₁.add h₂) hc]
  change (∫ z, u z+v z ∂M.prod N) + _ = _
  rw [integral_add h₁ h₂]
  dsimp only [u,v]
  have hμ := integral_fun_fst (μ := M) (ν := N) (fun z : Factor × Factor => siteCost z.1 z.2)
  have hν := integral_fun_snd (μ := M) (ν := N) (fun z : Factor × Factor => siteCost z.1 z.2)
  rw [hμ,hν]
  simp only [probReal_univ,one_smul]
  unfold crossLaw
  rw [ProbabilityMeasure.toMeasure_map,integral_map measurable_crossWarning.aemeasurable hl.aestronglyMeasurable]
  rfl

/-- The split-field sum of squares before applying the Poisson superposition
identity. It holds for any two sign-factor laws with finite inverse. -/
theorem joined_site_gap (μ ν : ProbabilityMeasure Factor)
    (hm : Integrable (fun a : Factor => (a:ℝ)⁻¹) (μ : Measure _))
    (hn : Integrable (fun a : Factor => (a:ℝ)⁻¹) (ν : Measure _)) :
    HasSum (fun j : ℕ =>
      (∑ i ∈ Finset.range (j+1+1), ((j+1).choose i:ℝ) *
        (rootMixedMoment μ i (j+1-i) - rootMixedMoment ν i (j+1-i))^2) / (j+1:ℕ))
      (joinedSite μ μ + joinedSite ν ν - 2*joinedSite μ ν) := by
  have lift (a : ProbabilityMeasure Factor) (ha : Integrable (fun x : Factor => (x:ℝ)⁻¹) (a : Measure Factor)) :
      Integrable (fun x : Factor × Factor => (x.1:ℝ)⁻¹) (a.prod a : Measure _) := by
    change Integrable _ ((a : Measure Factor).prod (a : Measure Factor))
    exact ha.comp_fst (a : Measure Factor)
  have H (a b : ProbabilityMeasure Factor) (ha : Integrable (fun x : Factor => (x:ℝ)⁻¹) (a : Measure _))
      (hb : Integrable (fun x : Factor => (x:ℝ)⁻¹) (b : Measure _)) :=
    hasSum_logCost _ (cross_inverse_finite (a.prod a) (b.prod b) (lift _ ha) (lift _ hb))
  have S := ((H μ μ hm hm).add (H ν ν hn hn)).sub ((H μ ν hm hn).mul_left 2)
  rw [split_joined μ μ hm hm,split_joined ν ν hn hn,split_joined μ ν hm hn]
  convert S using 1
  · ext j
    rw [←split_moment_difference]
    try dsimp only [Pi.add_apply,Pi.sub_apply]
    ring
  · ring

theorem twice_joined_le (μ ν : ProbabilityMeasure Factor)
    (hm : Integrable (fun a : Factor => (a:ℝ)⁻¹) (μ : Measure _))
    (hn : Integrable (fun a : Factor => (a:ℝ)⁻¹) (ν : Measure _)) :
    2*joinedSite μ ν ≤ joinedSite μ μ + joinedSite ν ν := by
  apply sub_nonneg.mp
  exact (joined_site_gap μ ν hm hn).nonneg (fun j => div_nonneg
    (Finset.sum_nonneg (fun i _ => mul_nonneg (Nat.cast_nonneg _) (sq_nonneg _))) (by positivity))

private theorem factor_moment_integrable (μ : ProbabilityMeasure Factor) (n : ℕ) :
    Integrable (fun a : Factor => (a:ℝ)^n) (μ : Measure Factor) := by
  apply (integrable_const (μ := (μ : Measure Factor)) (1:ℝ)).mono' (by fun_prop)
  exact ae_of_all _ fun a => by rw [Real.norm_eq_abs,abs_of_nonneg (pow_nonneg a.2.1.le _)]; exact pow_le_one₀ a.2.1.le a.2.2

theorem factor_complement_polynomial (w : ProbabilityMeasure Factor) (n : ℕ) : moment (w.map signComplement) n =
    ∑ j ∈ Finset.range (n+1), (((-1:ℝ)^j)*(n.choose j:ℝ))*(∫ a : Factor,(a:ℝ)^j ∂(w : Measure Factor)) := by
  unfold moment
  rw [ProbabilityMeasure.toMeasure_map,integral_map measurable_signComplement.aemeasurable (by fun_prop : AEStronglyMeasurable (fun x : Message => (x:ℝ)^n) _)]
  have pol (a : Factor) : (signComplement a:ℝ)^n =
      ∑ j ∈ Finset.range (n+1), (((-1:ℝ)^j)*(n.choose j:ℝ))*(a:ℝ)^j := by
    change (1-(a:ℝ))^n = _
    rw [show 1-(a:ℝ) = (-1)*(a:ℝ)+1 by ring,add_pow]
    apply Finset.sum_congr rfl
    intro j _
    simp; ring
  simp_rw [pol]
  rw [integral_finset_sum _ (fun j _ => (factor_moment_integrable w j).const_mul _)]
  simp only [integral_const_mul]

/-- A sign-factor law is identified by its (ordinary) positive moments. -/
theorem factorLaw_ext {μ ν : ProbabilityMeasure Factor}
    (h : ∀ n : ℕ, (∫ a : Factor, (a:ℝ)^n ∂(μ : Measure Factor)) =
      ∫ a : Factor, (a:ℝ)^n ∂(ν : Measure Factor)) : μ = ν := by
  let F := fun w : ProbabilityMeasure Factor => w.map signComplement
  have p := factor_complement_polynomial
  have e : F μ = F ν := law_eq_of_moments fun n => by simp only [F,p,h]
  let back (r : Message) : Factor := ⟨1-(r:ℝ),sub_pos.mpr r.2.2,sub_le_self _ r.2.1⟩
  have bm : Measurable back := by unfold back; fun_prop
  have undo (w : ProbabilityMeasure Factor) : (F w).map back = w := by
    apply ProbabilityMeasure.toMeasure_injective
    simp only [F,ProbabilityMeasure.toMeasure_map,Measure.map_map bm measurable_signComplement]
    have iden : back ∘ signComplement = id := by
      funext a; apply Subtype.ext; change 1-(1-(a:ℝ)) = (a:ℝ); ring
    rw [iden,Measure.map_id]
  rw [← undo μ,e,undo]

@[fun_prop] theorem measurable_jointFactor :
    Measurable (fun ab : Factor × Factor => jointFactor ab.1 ab.2) := by unfold jointFactor; fun_prop

def jointSignLaw (μ ν : ProbabilityMeasure Factor) : ProbabilityMeasure Factor :=
  (μ.prod ν).map (fun x => jointFactor x.1 x.2)

theorem factor_power (rate : ℝ≥0) (w : Law) (j : ℕ) :
    (∫ a : Factor, (a:ℝ)^j ∂(signLaw rate w : Measure Factor)) =
      Real.exp ((rate:ℝ)*(warningPower w j-1)) := by
  apply (compound_transform rate w (fun a : Factor => (a:ℝ)^j) (fun p : Message => (1-(p:ℝ))^j)
    (by fun_prop) (fun a => pow_nonneg a.2.1.le _) _ (fun p => pow_nonneg (sub_pos.mpr p.2.2).le _) _).2
  · apply (integrable_const (μ := (w : Measure Message)) (1:ℝ)).mono' (by fun_prop)
    exact ae_of_all _ fun p => by rw [Real.norm_eq_abs,abs_of_nonneg (pow_nonneg (sub_pos.mpr p.2.2).le _)]; exact pow_le_one₀ (sub_pos.mpr p.2.2).le (sub_le_self _ p.2.1)
  · intro n a; change (∏ i, (1-(a i:ℝ)))^j = ∏ i, (1-(a i:ℝ))^j; rw [Finset.prod_pow]

/-- Superpose any two marked Poisson sign fields whose intensity moments
add. This includes the density midpoint and the warning-mixture midpoint. -/
theorem sign_superposition {r s t : ℝ≥0} {u v w : Law}
    (h : ∀ j : ℕ, (r:ℝ)*(warningPower u j-1)+(s:ℝ)*(warningPower v j-1) =
      (t:ℝ)*(warningPower w j-1)) :
    jointSignLaw (signLaw r u) (signLaw s v) = signLaw t w := by
  apply factorLaw_ext
  intro j
  unfold jointSignLaw
  rw [ProbabilityMeasure.toMeasure_map,integral_map measurable_jointFactor.aemeasurable
    (by fun_prop : AEStronglyMeasurable (fun a : Factor => (a:ℝ)^j) _)]
  change (∫ z : Factor × Factor, ((z.1:ℝ)*(z.2:ℝ))^j
    ∂(signLaw r u : Measure Factor).prod (signLaw s v : Measure Factor)) = _
  simp_rw [mul_pow]
  rw [integral_prod_mul (fun a : Factor => (a:ℝ)^j) (fun a : Factor => (a:ℝ)^j),factor_power,factor_power,factor_power,←Real.exp_add,h]

private def rearrange (z : (Factor × Factor) × (Factor × Factor)) :
    (Factor × Factor) × (Factor × Factor) := ((z.1.1,z.2.1),(z.1.2,z.2.2))

private theorem rearrange_preserves (a b : Measure Factor) [SFinite a] [SFinite b] :
    MeasurePreserving rearrange ((a.prod a).prod (b.prod b)) ((a.prod b).prod (a.prod b)) := by
  have e₁ := measurePreserving_prodAssoc a a (b.prod b)
  have e₂ := (MeasurePreserving.id a).prod (MeasurePreserving.symm _ (measurePreserving_prodAssoc a b b))
  have e₃ := (MeasurePreserving.id a).prod (Measure.measurePreserving_swap (μ := a) (ν := b) |>.prod (MeasurePreserving.id b))
  have e₄ := (MeasurePreserving.id a).prod (measurePreserving_prodAssoc b a b)
  have e₅ := MeasurePreserving.symm _ (measurePreserving_prodAssoc a b (a.prod b))
  exact e₅.comp (e₄.comp (e₃.comp (e₂.comp e₁)))

theorem joined_as_halfCost (μ ν : ProbabilityMeasure Factor) :
    joinedSite μ ν = halfCost (jointSignLaw μ ν) := by
  let a : Measure Factor := μ
  let b : Measure Factor := ν
  let f (z : Factor × Factor) := jointFactor z.1 z.2
  let C (z : Factor × Factor) := siteCost z.1 z.2
  have hC : Measurable C := by unfold C siteCost normalizer; fun_prop
  have hF : Measurable (Prod.map f f) := measurable_jointFactor.prodMap measurable_jointFactor
  have eqn : ((jointSignLaw μ ν : Measure Factor).prod (jointSignLaw μ ν : Measure Factor)) =
      Measure.map (Prod.map f f) ((a.prod b).prod (a.prod b)) := by
    exact Measure.map_prod_map _ _ measurable_jointFactor measurable_jointFactor
  change _ = ∫ z, C z ∂(jointSignLaw μ ν : Measure Factor).prod (jointSignLaw μ ν : Measure Factor)
  rw [eqn,integral_map hF.aemeasurable hC.aestronglyMeasurable]
  change _ = ∫ z, (C ∘ Prod.map f f) z ∂(a.prod b).prod (a.prod b)
  rw [←(rearrange_preserves a b).map_eq,integral_map (rearrange_preserves a b).aemeasurable
    (hC.comp hF).aestronglyMeasurable]
  rfl

theorem poissonSite_midpoint {r s t : ℝ≥0} {u v w : Law} (hu : finiteInverse u) (hv : finiteInverse v)
    (mid : ∀ j : ℕ, (r:ℝ)*(warningPower u j-1)+(s:ℝ)*(warningPower v j-1) =
      (t:ℝ)*(warningPower w j-1)) :
    2*poissonSite t w ≤ poissonSite (r+r) u + poissonSite (s+s) v := by
  have su (r : ℝ≥0) (u : Law) :
      jointSignLaw (signLaw r u) (signLaw r u) = signLaw (r+r) u :=
    sign_superposition fun j => by push_cast; ring
  have hj := twice_joined_le (signLaw r u) (signLaw s v) (sign_inverse r u hu).1 (sign_inverse s v hv).1
  rw [joined_as_halfCost,joined_as_halfCost,joined_as_halfCost,su,su,sign_superposition mid] at hj
  exact hj

private def fieldPair (z : (Factor × Factor) × (Factor × Factor)) : Factor × Factor :=
  (jointFactor z.1.1 z.2.1,jointFactor z.1.2 z.2.2)

private theorem joint_integral (μ ν : ProbabilityMeasure Factor)
    (f : Factor × Factor → ℝ) (hf : Measurable f) :
    (∫ z, f (fieldPair z) ∂((μ : Measure Factor).prod μ).prod ((ν : Measure Factor).prod ν)) =
      ∫ z, f z ∂(jointSignLaw μ ν : Measure Factor).prod (jointSignLaw μ ν) := by
  let a : Measure Factor := μ
  let b : Measure Factor := ν
  let g (z : Factor × Factor) := jointFactor z.1 z.2
  have hF : Measurable (Prod.map g g) := measurable_jointFactor.prodMap measurable_jointFactor
  have eqn : ((jointSignLaw μ ν : Measure Factor).prod (jointSignLaw μ ν : Measure Factor)) =
      Measure.map (Prod.map g g) ((a.prod b).prod (a.prod b)) := by
    exact Measure.map_prod_map _ _ measurable_jointFactor measurable_jointFactor
  rw [eqn,integral_map hF.aemeasurable hf.aestronglyMeasurable]
  change _ = ∫ z, (f ∘ Prod.map g g) z ∂(a.prod b).prod (a.prod b)
  rw [←(rearrange_preserves a b).map_eq,integral_map (rearrange_preserves a b).aemeasurable
    (hf.comp hF).aestronglyMeasurable]
  rfl

private def freeMass (z : Factor × Factor) : ℝ := z.1.1*z.2.1/normalizer z.1 z.2

private theorem free_eq (z : Factor × Factor) : freeMass z = 1-rootMonomial 1 0 z-rootMonomial 0 1 z := by
  have symm : normalizer z.2 z.1 = normalizer z.1 z.2 := by unfold normalizer; ring
  simp only [freeMass,rootMonomial,root,pow_one,pow_zero,mul_one,one_mul,symm]
  field_simp [(normalizer_pos _ _).ne']
  unfold normalizer; ring

private theorem halfLoss (x y : Factor × Factor) :
    ((x.1:ℝ)*(x.2:ℝ)^2)*((1-(y.1:ℝ))*(y.2:ℝ)) ≤ freeMass x - freeMass (fieldPair (x,y)) := by
  let a : ℝ := x.1
  let b : ℝ := x.2
  let c : ℝ := y.1
  let d : ℝ := y.2
  let D := normalizer x.1 x.2 * normalizer (jointFactor x.1 y.1) (jointFactor x.2 y.2)
  have unit (i j : Factor) : normalizer i j ≤ 1 := by
    unfold normalizer
    nlinarith only [mul_nonneg (sub_nonneg.mpr i.2.2) (sub_nonneg.mpr j.2.2)]
  have Dp : 0 < D := mul_pos (normalizer_pos _ _) (normalizer_pos _ _)
  have Du : D ≤ 1 := mul_le_one₀ (unit _ _) (normalizer_pos _ _).le (unit _ _)
  have n₁ : 0 ≤ (a*b^2)*((1-c)*d) := mul_nonneg (mul_nonneg x.1.2.1.le (sq_nonneg _))
      (mul_nonneg (sub_nonneg.mpr y.1.2.2) y.2.2.1.le)
  have n₂ : 0 ≤ a*b*(a*c*(1-d)) := mul_nonneg (mul_nonneg x.1.2.1.le x.2.2.1.le)
      (mul_nonneg (mul_nonneg x.1.2.1.le y.1.2.1.le) (sub_nonneg.mpr y.2.2.2))
  have idn : (freeMass x - freeMass (fieldPair (x,y)))*D = a*b*(a*c*(1-d)) + (a*b^2)*((1-c)*d) := by
    unfold freeMass fieldPair D a b c d
    dsimp only [Prod.fst,Prod.snd]
    field_simp [(normalizer_pos _ _).ne']
    simp [normalizer,jointFactor]
    ring
  apply (le_of_mul_le_mul_right (a := D) _ Dp)
  exact ((mul_le_of_le_one_right n₁ Du).trans (le_add_of_nonneg_left n₂)).trans_eq idn.symm

private theorem measurable_free : Measurable freeMass := by unfold freeMass normalizer; fun_prop

private theorem free_integrable (μ : ProbabilityMeasure Factor) :
    Integrable freeMass ((μ : Measure Factor).prod μ) := by
  exact (((integrable_const 1).sub (integrable_rootMonomial μ 1 0)).sub
    (integrable_rootMonomial μ 0 1)).congr (ae_of_all _ fun a => (free_eq a).symm)

private theorem expectation_free (μ : ProbabilityMeasure Factor) :
    (∫ a, freeMass a ∂(μ : Measure Factor).prod μ) = 1-2*rootMixedMoment μ 1 0 := by
  simp_rw [free_eq]
  let M : Measure (Factor × Factor) := (μ : Measure Factor).prod μ
  have h₁ : Integrable (fun a => 1-rootMonomial 1 0 a) M := (integrable_const 1).sub (integrable_rootMonomial μ 1 0)
  rw [integral_sub h₁ (integrable_rootMonomial μ 0 1),
    integral_sub (integrable_const _) (integrable_rootMonomial μ 1 0),integral_const,probReal_univ,one_smul]
  change 1-rootMixedMoment μ 1 0-rootMixedMoment μ 0 1=_
  rw [symmetric_root_moment μ 0 1]; ring

private theorem factor_integral_pos (μ : ProbabilityMeasure Factor) (n : ℕ) :
    0 < ∫ a : Factor, (a:ℝ)^n ∂(μ : Measure Factor) := by
  rw [integral_pos_iff_support_of_nonneg (fun a => pow_nonneg a.2.1.le n) (factor_moment_integrable μ n)]
  have support : Function.support (fun a : Factor => (a:ℝ)^n) = univ :=
    eq_univ_of_forall fun a => (pow_pos a.2.1 n).ne'
  simp [support]

/-- The average forcing probability strictly increases on adding an
independent sign field that has positive probability of attenuation. -/
theorem joint_root_mean_grows (μ ν : ProbabilityMeasure Factor)
    (hn : (∫ a : Factor, (a:ℝ) ∂(ν : Measure _)) < 1) :
    rootMixedMoment μ 1 0 < rootMixedMoment (jointSignLaw μ ν) 1 0 := by
  let M : Measure (Factor × Factor) := (μ : Measure Factor).prod μ
  let N : Measure (Factor × Factor) := (ν : Measure Factor).prod ν
  let f (z : Factor × Factor) := (z.1:ℝ)*(z.2:ℝ)^2
  let g (z : Factor × Factor) := (1-(z.1:ℝ))*(z.2:ℝ)
  have pure (u : ProbabilityMeasure Factor) : Integrable (fun a : Factor => (a:ℝ)) (u : Measure Factor) := by
    simpa only [pow_one] using factor_moment_integrable u 1
  have complement : Integrable (fun a : Factor => 1-(a:ℝ)) (ν : Measure Factor) := (integrable_const 1).sub (pure ν)
  have fi : Integrable f M := (pure μ).mul_prod (factor_moment_integrable μ 2)
  have gi : Integrable g N := complement.mul_prod (pure ν)
  have fp : 0 < ∫ a, f a ∂M := by
    rw [show (∫ a, f a ∂M) = _ from integral_prod_mul (fun a : Factor => (a:ℝ)) (fun a : Factor => (a:ℝ)^2)]
    exact mul_pos (by simpa only [pow_one] using factor_integral_pos μ 1) (factor_integral_pos μ 2)
  have gp : 0 < ∫ a, g a ∂N := by
    rw [show (∫ a, g a ∂N) = _ from integral_prod_mul (fun a : Factor => 1-(a:ℝ)) (fun a : Factor => (a:ℝ))]
    rw [integral_sub (integrable_const _) (pure ν),integral_const,probReal_univ,one_smul]
    exact mul_pos (sub_pos.mpr hn) (by simpa only [pow_one] using factor_integral_pos ν 1)
  have fieldMap : Measurable fieldPair :=
    (measurable_jointFactor.comp (measurable_fst.fst.prodMk measurable_snd.fst)).prodMk
    (measurable_jointFactor.comp (measurable_fst.snd.prodMk measurable_snd.snd))
  have jointInt : Integrable (fun z => freeMass (fieldPair z)) (M.prod N) := by
    apply (integrable_const (μ := M.prod N) (1:ℝ)).mono' (measurable_free.comp fieldMap).aestronglyMeasurable
    apply ae_of_all
    intro z
    have l : 0 ≤ freeMass (fieldPair z) := div_nonneg (mul_nonneg (jointFactor _ _).2.1.le (jointFactor _ _).2.1.le) (normalizer_pos _ _).le
    change ‖freeMass (fieldPair z)‖ ≤ 1
    rw [Real.norm_eq_abs,abs_of_nonneg l,free_eq]
    have nn (i j : ℕ) : 0 ≤ rootMonomial i j (fieldPair z) :=
      mul_nonneg (pow_nonneg (root _ _).2.1 _) (pow_nonneg (root _ _).2.1 _)
    linarith [nn 1 0,nn 0 1]
  have upper := integral_mono (fi.mul_prod gi) (((free_integrable μ).comp_fst N).sub jointInt) (fun z => halfLoss z.1 z.2)
  change (∫ z : (Factor × Factor) × (Factor × Factor), f z.1*g z.2 ∂M.prod N) ≤
      ∫ z, freeMass z.1 - freeMass (fieldPair z) ∂M.prod N at upper
  rw [integral_prod_mul f g, integral_sub ((free_integrable μ).comp_fst N) jointInt,integral_fun_fst,probReal_univ,one_smul,
    joint_integral μ ν freeMass measurable_free,expectation_free,expectation_free] at upper
  linarith only [upper,mul_pos fp gp]

theorem strict_joined_of_different_means (μ ν : ProbabilityMeasure Factor)
    (hm : Integrable (fun a : Factor => (a:ℝ)⁻¹) (μ : Measure _))
    (hn : Integrable (fun a : Factor => (a:ℝ)⁻¹) (ν : Measure _))
    (different : rootMixedMoment μ 1 0 ≠ rootMixedMoment ν 1 0) :
    2*joinedSite μ ν < joinedSite μ μ + joinedSite ν ν := by
  let S := joined_site_gap μ ν hm hn
  have bound := S.summable.le_tsum 0 (fun i _ => div_nonneg
    (Finset.sum_nonneg fun j _ => mul_nonneg (Nat.cast_nonneg _) (sq_nonneg _)) (by positivity))
  rw [S.tsum_eq] at bound
  norm_num [Finset.sum_range_succ] at bound
  have h := sq_pos_of_ne_zero (sub_ne_zero.mpr different)
  nlinarith only [bound,h,sq_nonneg (rootMixedMoment μ 0 1 - rootMixedMoment ν 0 1)]

private theorem same_sign_sum (r s : ℝ≥0) (u : Law) :
    jointSignLaw (signLaw r u) (signLaw s u) = signLaw (r+s) u :=
  sign_superposition fun j => by push_cast; ring

theorem poisson_mean_strict {r s : ℝ≥0} (hrs : r < s) {w : Law} (hw : 0 < moment w 1) :
    rootMixedMoment (signLaw r w) 1 0 < rootMixedMoment (signLaw s w) 1 0 := by
  have hr : 0 < (s-r : ℝ≥0) := tsub_pos_of_lt hrs
  have hrate : (0:ℝ) < (s-r : ℝ≥0) := hr
  have hn : (∫ a : Factor, (a:ℝ) ∂(signLaw (s-r) w : Measure Factor)) < 1 := by
    rw [sign_mean, Real.exp_lt_one_iff]; exact mul_neg_of_neg_of_pos (neg_neg_of_pos hrate) hw
  have h := joint_root_mean_grows (signLaw r w) (signLaw (s-r) w) hn
  rwa [same_sign_sum,add_tsub_cancel_of_le hrs.le] at h

/-- Strict midpoint convexity in the actual Poisson rate, for positive warnings. -/
theorem poissonSite_strict_midpoint {r s : ℝ≥0} (hrs : r < s) {w : Law}
    (hi : finiteInverse w) (hw : 0 < moment w 1) :
    2*poissonSite ((r+s)/2) w < poissonSite r w + poissonSite s w := by
  have hlt : r/2 < s/2 := div_lt_div_of_pos_right hrs (by norm_num)
  have h := strict_joined_of_different_means (signLaw (r/2) w) (signLaw (s/2) w)
    (sign_inverse _ w hi).1 (sign_inverse _ w hi).1 (poisson_mean_strict hlt hw).ne
  rw [joined_as_halfCost,joined_as_halfCost,joined_as_halfCost,
      same_sign_sum,same_sign_sum,same_sign_sum,←add_div,add_halves,add_halves] at h
  exact h

/-- On an interval a strictly midpoint-convex continuous function is strictly
convex. Apply the extreme value theorem to the difference from each chord. -/
private theorem strict_of_midpoint {f : ℝ → ℝ} {S : Set ℝ} (cS : Convex ℝ S) (cf : ContinuousOn f S)
    (mid : ∀ x ∈ S, ∀ y ∈ S, x < y → 2*f ((x+y)/2) < f x+f y) :
    StrictConvexOn ℝ S f := by
  apply LinearOrder.strictConvexOn_of_lt cS
  intro x hx y hy hxy a b ha hb hab
  let lerp (v : ℝ) := x+v*(y-x)
  let g (v : ℝ) := f (lerp v) - (f x + v*(f y-f x))
  have mem (v : ℝ) (hv : v ∈ Icc 0 1) : lerp v ∈ S := by
    apply cS.ordConnected.out hx hy
    constructor
    · exact le_add_of_nonneg_right (mul_nonneg hv.1 (sub_nonneg.mpr hxy.le))
    · have h := mul_le_mul_of_nonneg_right hv.2 (sub_nonneg.mpr hxy.le)
      dsimp [lerp]; linarith only [h]
  have cg : ContinuousOn g (Icc 0 1) :=
    (cf.comp (by unfold lerp; fun_prop) mem).sub (by fun_prop)
  have inside (u : ℝ) (hu : u ∈ Ioo 0 1) : ¬IsMaxOn g (Icc 0 1) u := by
    intro hm
    let e := min u (1-u)
    have he : 0 < e := lt_min hu.1 (sub_pos.mpr hu.2)
    have left : u-e ∈ Icc 0 1 := ⟨sub_nonneg.mpr (min_le_left _ _), by linarith [hu.2]⟩
    have right : u+e ∈ Icc 0 1 := ⟨by linarith [hu.1],by linarith [show e ≤ 1-u from min_le_right _ _]⟩
    have hl := (isMaxOn_iff.mp hm) (u-e) left
    have hr := (isMaxOn_iff.mp hm) (u+e) right
    have ordered : lerp (u-e) < lerp (u+e) := by
      apply add_lt_add_right
      exact mul_lt_mul_of_pos_right (by linarith) (sub_pos.mpr hxy)
    have h := mid _ (mem _ left) _ (mem _ right) ordered
    rw [show (lerp (u-e)+lerp (u+e))/2=lerp u by unfold lerp; ring] at h
    dsimp only [g] at hl hr
    linarith only [hl,hr,h]
  have e₀ : g 0=0 := by simp [g,lerp]
  have e₁ : g 1=0 := by simp [g,lerp]
  obtain ⟨v,hv,hm⟩ := isCompact_Icc.exists_isMaxOn (nonempty_Icc.mpr zero_le_one) cg
  have top : g v = 0 := by
    rcases eq_or_lt_of_le hv.1 with h|h
    · rw [←h,e₀]
    rcases eq_or_lt_of_le hv.2 with h'|h'
    · rw [h',e₁]
    exact (inside v ⟨h,h'⟩ hm).elim
  have hb' : b ∈ Ioo (0:ℝ) 1 := ⟨hb,by linarith⟩
  have upper : g b ≤ g v := isMaxOn_iff.mp hm _ ⟨hb'.1.le,hb'.2.le⟩
  have below : g b < 0 := by
    rw [top] at upper
    refine lt_of_le_of_ne upper ?_
    intro equal
    exact inside b hb' (isMaxOn_iff.mpr fun z hz => (isMaxOn_iff.mp hm z hz).trans_eq (top.trans equal.symm))
  have eqarg : a • x+b • y = lerp b := by simp only [smul_eq_mul,lerp]; nlinarith [congrArg (·*x) hab]
  rw [eqarg]
  change f (lerp b) < a*f x + b*f y
  dsimp only [g] at below
  nlinarith only [below,congrArg (·*f x) hab]

theorem score_strictConvexOn_density (k : ℕ) (hk : 2 < k) (x : Law)
    (hi : finiteInverse x) (hp : 0 < moment x 1) (S : Set ℝ)
    (cS : Convex ℝ S) (positive : ∀ t ∈ S, 0 < t) :
    StrictConvexOn ℝ S (fun t : ℝ => score k hk t.toNNReal x) := by
  let w := productLaw (k-1) (by omega) x
  have hwi : finiteInverse w := finiteInverse_productLaw _ _ x hi
  have hwp : 0 < moment w 1 := by rw [show moment w 1 = _ from productLaw_moment _ _ x 1]; exact pow_pos hp _
  apply strict_of_midpoint cS
  · exact fun t ht => (score_density_derivative k hk x hi t (positive t ht)).continuousAt.continuousWithinAt
  intro u hu v hv huv
  let rate (a : ℝ) := countRate k a.toNNReal
  have repr (a : ℝ) (ha : 0 ≤ a) : (rate a : ℝ) = k*a/2 := by simp [rate,countRate,Real.coe_toNNReal a ha]
  have ru := positive u hu
  have rv := positive v hv
  have hm : 0 ≤ (u+v)/2 := by positivity
  have kpos : 0 < (k:ℝ) := by exact_mod_cast (show 0 < k by omega)
  have lt : rate u < rate v := by
    change (rate u : ℝ) < (rate v : ℝ)
    rw [repr _ ru.le,repr _ rv.le]
    exact div_lt_div_of_pos_right (mul_lt_mul_of_pos_left huv kpos) (by norm_num)
  have split : (rate u+rate v)/2=rate ((u+v)/2) := by
    apply NNReal.eq
    simp only [NNReal.coe_div,NNReal.coe_add,NNReal.coe_ofNat,repr _ ru.le,repr _ rv.le,repr _ hm]
    ring
  have h := poissonSite_strict_midpoint lt hwi hwp
  rw [split] at h
  let c := ((k-1:ℕ):ℝ)*clauseSlope k (by omega) x
  have eqn (a : ℝ) (ha : 0 ≤ a) : score k hk a.toNNReal x = poissonSite (rate a) w-a*c := by
    change poissonSite (rate a) w-((k-1:ℕ):ℝ)*(a.toNNReal:ℝ)*clauseSlope k (by omega) x = poissonSite (rate a) w-a*c
    rw [Real.coe_toNNReal _ ha]
    unfold c clauseSlope
    ring
  rw [eqn _ hm,eqn _ ru.le,eqn _ rv.le]
  linarith only [h]


/-- Two independent warnings, one from each input, give this interaction cost. -/
def interaction (x w : Law) : ℝ := ∫ ab : Message × Message, logCost (scaled ab.1 ab.2)
  ∂(x : Measure Message).prod w

private theorem interaction_gap (k : ℕ) (hk : 2 < k) (d x y : Law)
    (hd : finiteInverse d) (hx : finiteInverse x) (hy : finiteInverse y) :
    let w (z : Law) := productLaw (k-1) (by omega) z
    (k:ℝ)*(interaction d (w y)-interaction d (w x))-
        ((k-1:ℕ):ℝ)*(clauseSlope k (by omega) y-clauseSlope k (by omega) x) =
      (∑' j, momentGap k d x j)-(∑' j, momentGap k d y j) := by
  let w (z : Law) := productLaw (k-1) (by omega) z
  have hs := (((mixed_log_series d (w y) hd).sub (mixed_log_series d (w x) hd)).mul_left (k:ℝ)).sub
    (((clause_series k (by omega) y hy).sub (clause_series k (by omega) x hx)).mul_left ((k-1:ℕ):ℝ))
  have ht := (momentGap_summable k (by omega) d x hd hx).hasSum.sub
    (momentGap_summable k (by omega) d y hd hy).hasSum
  apply hs.unique
  apply ht.congr_fun
  intro j
  unfold momentGap powerGap slopeTerm w
  simp only [productLaw_moment,Nat.cast_sub (by omega : 1 ≤ k),Nat.cast_one]
  have powx : (moment x (j+1))^k = (moment x (j+1))^(k-1)*(moment x (j+1)) := by
    rw [←pow_succ,Nat.sub_add_cancel (by omega : 1 ≤ k)]
  have powy : (moment y (j+1))^k = (moment y (j+1))^(k-1)*(moment y (j+1)) := by
    rw [←pow_succ,Nat.sub_add_cancel (by omega : 1 ≤ k)]
  rw [powx,powy]
  ring

/-- The contribution of the clause series converts the site supporting-plane
inequality to a lower bound on the gain of the actual SP score. -/
theorem score_gain_of_site_tangent (k : ℕ) (hk : 2 < k) (α : ℝ≥0) (x y : Law)
    (hx : finiteInverse x) (hy : finiteInverse y)
    (site : let w (z : Law) := productLaw (k-1) (by omega) z
            let d := update k hk α x
            2*(countRate k α : ℝ)*(interaction d (w y)-interaction d (w x)) ≤
              poissonSite (countRate k α) (w y)-poissonSite (countRate k α) (w x)) :
    let d := update k hk α x
    (α:ℝ)*((∑' j, momentGap k d x j)-(∑' j, momentGap k d y j)) ≤
      score k hk α y-score k hk α x := by
  let w (z : Law) := productLaw (k-1) (by omega) z
  let d := update k hk α x
  let r := countRate k α
  have hd := (inverse_update k hk α x hx).1
  have eqn := interaction_gap k hk d x y hd hx hy
  dsimp only at eqn ⊢
  rw [←eqn]
  change (α:ℝ)*((k:ℝ)*(interaction d (w y)-interaction d (w x))-
    ((k-1:ℕ):ℝ)*(clauseSlope k _ y-clauseSlope k _ x)) ≤
    (poissonSite r (w y)-((k-1:ℕ):ℝ)*(α:ℝ)*clauseSlope k _ y)-
    (poissonSite r (w x)-((k-1:ℕ):ℝ)*(α:ℝ)*clauseSlope k _ x)
  change 2*(r:ℝ)*(interaction d (w y)-interaction d (w x)) ≤ _ at site
  have hr : 2*(r:ℝ)=(α:ℝ)*k := by simp [r,countRate]; ring
  rw [hr] at site
  linarith only [site]


/-- Choose a warning from the second law with probability s and the first law otherwise. -/
def mixedWarnings (u v : Law) (s : Icc (0:ℝ) 1) : Law :=
  let a : ℝ≥0 := ⟨1-s,sub_nonneg.mpr s.2.2⟩
  let b : ℝ≥0 := ⟨s,s.2.1⟩
  ⟨(a:ℝ≥0∞) • (u : Measure Message) + (b:ℝ≥0∞) • (v : Measure Message), ⟨by
    have h : a+b=1 := NNReal.eq (by change 1-(s:ℝ)+s=1; ring)
    simp [Measure.add_apply,Measure.smul_apply,←ENNReal.coe_add,h]⟩⟩

theorem mixedWarnings_integral (u v : Law) (s : Icc (0:ℝ) 1) (g : Message → ℝ)
    (hu : Integrable g (u : Measure Message)) (hv : Integrable g (v : Measure Message)) :
    (∫ a, g a ∂(mixedWarnings u v s : Measure Message)) =
      (1-(s:ℝ))*(∫ a,g a ∂(u : Measure Message))+(s:ℝ)*(∫ a,g a ∂(v : Measure Message)) := by
  unfold mixedWarnings
  rw [ProbabilityMeasure.coe_mk,integral_add_measure (hu.smul_measure (by exact ENNReal.coe_ne_top)) (hv.smul_measure (by exact ENNReal.coe_ne_top)),
    integral_smul_measure,integral_smul_measure]
  rfl

theorem mixedWarnings_finite (u v : Law) (s : Icc (0:ℝ) 1)
    (hu : finiteInverse u) (hv : finiteInverse v) : finiteInverse (mixedWarnings u v s) :=
  (hu.smul_measure (by exact ENNReal.coe_ne_top)).add_measure (hv.smul_measure (by exact ENNReal.coe_ne_top))

theorem mixedWarnings_power (u v : Law) (s : Icc (0:ℝ) 1) (j : ℕ) :
    warningPower (mixedWarnings u v s) j =
      (1-(s:ℝ))*warningPower u j+(s:ℝ)*warningPower v j := by
  have cap (w : Law) : Integrable (fun p : Message => (1-(p:ℝ))^j) (w : Measure Message) := by
    apply (integrable_const (μ := (w : Measure Message)) (1:ℝ)).mono' (by fun_prop)
    exact ae_of_all _ fun p => by rw [Real.norm_eq_abs,abs_of_nonneg (pow_nonneg (sub_pos.mpr p.2.2).le _)]; exact pow_le_one₀ (sub_pos.mpr p.2.2).le (sub_le_self _ p.2.1)
  exact mixedWarnings_integral u v s _ (cap u) (cap v)

theorem mixedWarnings_zero (u v : Law) : mixedWarnings u v ⟨0,by constructor <;> norm_num⟩ = u := by
  apply ProbabilityMeasure.toMeasure_injective
  simp [mixedWarnings]
  change ((1:ℝ≥0):ℝ≥0∞) • (u : Measure Message) + ((0:ℝ≥0):ℝ≥0∞) • (v : Measure Message) = _
  simp

theorem mixedWarnings_one (u v : Law) : mixedWarnings u v ⟨1,by constructor <;> norm_num⟩ = v := by
  apply ProbabilityMeasure.toMeasure_injective
  simp [mixedWarnings]
  change ((0:ℝ≥0):ℝ≥0∞) • (u : Measure Message) + ((1:ℝ≥0):ℝ≥0∞) • (v : Measure Message) = _
  simp

theorem mixture_midpoint (r : ℝ≥0) (u v : Law) (hu : finiteInverse u) (hv : finiteInverse v)
    (s t : Icc (0:ℝ) 1) :
    2*poissonSite r (mixedWarnings u v ⟨((s:ℝ)+t)/2,⟨by linarith [s.2.1,t.2.1], by linarith [s.2.2,t.2.2]⟩⟩)
      ≤ poissonSite r (mixedWarnings u v s)+poissonSite r (mixedWarnings u v t) := by
  have middle : ∀ j : ℕ, ((r/2:ℝ≥0):ℝ)*(warningPower (mixedWarnings u v s) j-1)+((r/2:ℝ≥0):ℝ)*(warningPower (mixedWarnings u v t) j-1) =
      (r:ℝ)*(warningPower (mixedWarnings u v ⟨((s:ℝ)+t)/2,⟨by linarith [s.2.1,t.2.1], by linarith [s.2.2,t.2.2]⟩⟩) j-1) := by
    intro j; simp only [mixedWarnings_power,NNReal.coe_div,NNReal.coe_ofNat]; ring
  simpa only [add_halves] using poissonSite_midpoint (mixedWarnings_finite u v s hu hv) (mixedWarnings_finite u v t hu hv) middle


@[fun_prop] private theorem measurable_markInsert :
    Measurable (fun z : Factor × Message => insert z.1 z.2) := by unfold insert; fun_prop

def markComplement (r : ℝ≥0) (w v : Law) : Law :=
  (((signLaw r w).prod v).map (fun x => insert x.1 x.2)).map signComplement

theorem markComplement_power (r : ℝ≥0) (w v : Law) (n : ℕ) :
    moment (markComplement r w v) n =
      ∑ j ∈ Finset.range (n+1), ((-1:ℝ)^j*(n.choose j:ℝ))*
        (Real.exp ((r:ℝ)*(warningPower w j-1))*warningPower v j) := by
  unfold markComplement
  rw [factor_complement_polynomial]
  apply Finset.sum_congr rfl
  intro j _
  congr 1
  rw [ProbabilityMeasure.toMeasure_map,integral_map measurable_markInsert.aemeasurable
    (by fun_prop : AEStronglyMeasurable (fun a : Factor => (a:ℝ)^j) _)]
  change (∫ ab : Factor × Message, ((ab.1:ℝ)*(1-(ab.2:ℝ)))^j
    ∂(signLaw r w : Measure Factor).prod (v : Measure Message)) = _
  simp_rw [mul_pow]
  rw [integral_prod_mul (fun a : Factor => (a:ℝ)^j) (fun p : Message => (1-(p:ℝ))^j),factor_power]
  rfl

/-- Analytic extension of the n-th sign-complement moment of the warning mixture. -/
def polyMoment (r : ℝ≥0) (u v : Law) (n : ℕ) (s : ℝ) : ℝ :=
  ∑ j ∈ Finset.range (n+1), ((-1:ℝ)^j*(n.choose j:ℝ))*
    Real.exp ((r:ℝ)*((1-s)*warningPower u j+s*warningPower v j-1))

theorem polyMoment_value (r : ℝ≥0) (u v : Law) (n : ℕ) (s : Icc (0:ℝ) 1) :
    polyMoment r u v n s = moment (complementLaw r (mixedWarnings u v s)) n := by
  unfold polyMoment complementLaw
  rw [factor_complement_polynomial]
  simp only [factor_power,mixedWarnings_power]

theorem polyMoment_deriv (r : ℝ≥0) (u v : Law) (n : ℕ) (s : Icc (0:ℝ) 1) :
    HasDerivAt (polyMoment r u v n)
      ((r:ℝ)*(moment (markComplement r (mixedWarnings u v s) v) n -
        moment (markComplement r (mixedWarnings u v s) u) n)) (s:ℝ) := by
  let A (j : ℕ) := warningPower u j
  let B (j : ℕ) := warningPower v j
  let K (j : ℕ) := (-1:ℝ)^j*(n.choose j:ℝ)
  let H (j : ℕ) (t : ℝ) := (r:ℝ)*((1-t)*A j+t*B j-1)
  have term (j : ℕ) : HasDerivAt (fun t => K j*Real.exp (H j t))
      (K j*(Real.exp (H j s)*((r:ℝ)*(B j-A j)))) (s:ℝ) := by
    have d : HasDerivAt (H j) ((r:ℝ)*(B j-A j)) (s:ℝ) := by
      have h := (((((hasDerivAt_const (s:ℝ) (1:ℝ)).sub (hasDerivAt_id (s:ℝ))).mul_const (A j)).add
        ((hasDerivAt_id (s:ℝ)).mul_const (B j))).sub_const 1).const_mul (r:ℝ)
      convert! h using 1
      ring
    exact d.exp.const_mul _
  have full := HasDerivAt.fun_sum (u := Finset.range (n+1)) (fun j _ => term j)
  have eqn : (∑ j ∈ Finset.range (n+1), K j*(Real.exp (H j s)*((r:ℝ)*(B j-A j)))) =
      (r:ℝ)*(moment (markComplement r (mixedWarnings u v s) v) n-
        moment (markComplement r (mixedWarnings u v s) u) n) := by
    rw [markComplement_power,markComplement_power,←Finset.sum_sub_distrib,Finset.mul_sum]
    apply Finset.sum_congr rfl
    intro j _
    simp only [mixedWarnings_power,A,B,K,H]
    ring
  rw [←eqn]
  exact full

private theorem unit_moment (x : Law) (n : ℕ) : moment x n ≤ 1 := by
  apply (moment_antitone x (Nat.zero_le n)).trans
  simp [moment]

theorem polyMoment_slope_bound (r : ℝ≥0) (u v : Law) (n : ℕ) (s : Icc (0:ℝ) 1) :
    |polyMoment r u v n s-polyMoment r u v n 0| ≤ (r:ℝ)*(s:ℝ) := by
  let f := polyMoment r u v n
  let g (t : ℝ) := deriv f t
  have limit (t : ℝ) (ht : t ∈ Icc (0:ℝ) 1) : HasDerivAt f (g t) t :=
    (polyMoment_deriv r u v n ⟨t,ht⟩).differentiableAt.hasDerivAt
  have bound (t : ℝ) (ht : t ∈ Ico (0:ℝ) 1) : ‖g t‖ ≤ (r:ℝ) := by
    let z : Icc (0:ℝ) 1 := ⟨t,ht.1,ht.2.le⟩
    change |deriv (polyMoment r u v n) z| ≤ (r:ℝ)
    rw [(polyMoment_deriv r u v n z).deriv,abs_mul,abs_of_nonneg r.coe_nonneg]
    apply mul_le_of_le_one_right r.coe_nonneg
    apply abs_le.mpr
    constructor <;> linarith only [moment_nonneg (markComplement r (mixedWarnings u v z) v) n,
      moment_nonneg (markComplement r (mixedWarnings u v z) u) n,
      unit_moment (markComplement r (mixedWarnings u v z) v) n,unit_moment (markComplement r (mixedWarnings u v z) u) n]
  simpa only [sub_zero, Real.norm_eq_abs, f] using
    norm_image_sub_le_of_norm_deriv_le_segment' (fun t ht => (limit t ht).hasDerivWithinAt) bound s s.2


private def dyadicPart (n : ℕ) : Icc (0:ℝ) 1 :=
  ⟨(1/2:ℝ)^n,(pow_pos (by norm_num) _).le,pow_le_one₀ (by norm_num) (by norm_num)⟩

private theorem dyadic_chord (r : ℝ≥0) (u v : Law) (hu : finiteInverse u) (hv : finiteInverse v) (n : ℕ) :
    poissonSite r (mixedWarnings u v (dyadicPart n))-poissonSite r u ≤
      (dyadicPart n:ℝ)*(poissonSite r v-poissonSite r u) := by
  induction n with
  | zero =>
    have e : dyadicPart 0=⟨1,by constructor <;> norm_num⟩ := Subtype.ext (pow_zero _)
    rw [e,mixedWarnings_one]; exact (one_mul _).symm.le
  | succ n ih =>
    let z : Icc (0:ℝ) 1 := ⟨0,by constructor <;> norm_num⟩
    have half := mixture_midpoint r u v hu hv z (dyadicPart n)
    have e : (⟨((z:ℝ)+(dyadicPart n:ℝ))/2,⟨by linarith [z.2.1,(dyadicPart n).2.1],by linarith [z.2.2,(dyadicPart n).2.2]⟩⟩ : Icc (0:ℝ) 1) = dyadicPart (n+1) := by
      apply Subtype.ext
      change (0+(1/2:ℝ)^n)/2=(1/2:ℝ)^(n+1)
      rw [pow_succ]; ring
    rw [e,show mixedWarnings u v z=u from mixedWarnings_zero u v] at half
    have s : (dyadicPart (n+1):ℝ)=(dyadicPart n:ℝ)/2 := by change (1/2:ℝ)^(n+1)=(1/2:ℝ)^n/2; rw [pow_succ]; ring
    rw [s]
    linarith only [half,ih]

/-- Supporting plane in the warning intensities. The direction derivative is
the change in the expected cost of one additional warning. -/
theorem warning_site_tangent (r : ℝ≥0) (u v : Law) (hu : finiteInverse u) (hv : finiteInverse v) :
    2*(r:ℝ)*(interaction (complementLaw r u) (markComplement r u v)-
      interaction (complementLaw r u) (markComplement r u u)) ≤ poissonSite r v-poissonSite r u := by
  let W := mixedWarnings u v
  let B (j : ℕ) := polyMoment r u v (j+1)
  let b (j : ℕ) := moment (complementLaw r u) (j+1)
  let d (j : ℕ) : ℝ := (j+1:ℕ)
  let δ (j : ℕ) := moment (markComplement r u v) (j+1)-moment (markComplement r u u) (j+1)
  let f (n j : ℕ) := (2*b j/d j)*((B j (dyadicPart n)-B j 0)/(dyadicPart n:ℝ))
  let g (j : ℕ) := (2*b j/d j)*((r:ℝ)*δ j)
  let m (j : ℕ) := (2*(r:ℝ))*(b j/d j)
  have ci := (complement_inverse r u hu).1
  have bZ (j : ℕ) : B j 0=b j := by
    have h := polyMoment_value r u v (j+1) ⟨0,by constructor <;> norm_num⟩
    rwa [mixedWarnings_zero] at h
  have epos (n : ℕ) : 0 < (dyadicPart n:ℝ) := pow_pos (by norm_num) _
  have hd (j : ℕ) : 0 < d j := by dsimp [d]; positivity
  have hb (j : ℕ) : 0 ≤ b j := moment_nonneg _ _
  have kpos (j : ℕ) : 0 ≤ 2*b j/d j := div_nonneg (mul_nonneg (by norm_num) (hb j)) (hd j).le
  have major := (hasSum_logCost (complementLaw r u) ci).summable.mul_left (2*(r:ℝ))
  have bound (n j : ℕ) : ‖f n j‖ ≤ m j := by
    have lo := polyMoment_slope_bound r u v (j+1) (dyadicPart n)
    change |(2*b j/d j)*((B j (dyadicPart n)-B j 0)/(dyadicPart n:ℝ))| ≤ _
    rw [abs_mul,abs_of_nonneg (kpos j),abs_div,abs_of_pos (epos n)]
    exact (mul_le_mul_of_nonneg_left ((div_le_iff₀ (epos n)).mpr lo) (kpos j)).trans_eq (by unfold m; ring)
  have base (j : ℕ) : HasDerivAt (B j) ((r:ℝ)*δ j) 0 := by
    have h := polyMoment_deriv r u v (j+1) ⟨0,by constructor <;> norm_num⟩
    rwa [mixedWarnings_zero] at h
  have hz : Tendsto (fun n : ℕ => (dyadicPart n:ℝ)) atTop (𝓝[≠] (0:ℝ)) :=
    tendsto_nhdsWithin_iff.mpr ⟨tendsto_pow_atTop_nhds_zero_of_lt_one (by norm_num) (by norm_num),
      Filter.Eventually.of_forall fun n => (epos n).ne'⟩
  have coord (j : ℕ) : Tendsto (fun n => f n j) atTop (𝓝 (g j)) := by
    have h := (hasDerivAt_iff_tendsto_slope.mp (base j)).comp hz
    simpa only [f,g,Function.comp_apply,slope_fun_def_field,sub_zero] using h.const_mul (2*b j/d j)
  have limit : Tendsto (fun n => ∑' j, f n j) atTop (𝓝 (∑' j, g j)) :=
    tendsto_tsum_of_dominated_convergence major coord (Filter.Eventually.of_forall bound)
  have bound_site (n : ℕ) : (∑' j, f n j) ≤ poissonSite r v-poissonSite r u := by
    let p := dyadicPart n
    have value := ((site_series r (W p) (mixedWarnings_finite u v p hu hv)).sub (site_series r u hu)).div_const (p:ℝ)
    have ss : Summable (f n) := major.of_norm_bounded (bound n)
    have cmp (j : ℕ) : f n j ≤
        (moment (complementLaw r (W p)) (j+1)^2/(j+1:ℕ)-moment (complementLaw r u) (j+1)^2/(j+1:ℕ))/(p:ℝ) := by
      have veq := polyMoment_value r u v (j+1) p
      change (2*b j/d j)*((B j p-B j 0)/(p:ℝ)) ≤ ((moment (complementLaw r (W p)) (j+1))^2/d j-(b j)^2/d j)/(p:ℝ)
      rw [bZ,←show B j p = _ from veq]
      have ex : (2*b j/d j)*((B j p-b j)/(p:ℝ))= (2*b j*(B j p-b j)/d j)/(p:ℝ) := by ring
      rw [ex,←sub_div]
      exact div_le_div_of_nonneg_right (div_le_div_of_nonneg_right (by nlinarith only [sq_nonneg (B j p-b j)]) (hd j).le) (epos n).le
    have le := ss.tsum_le_tsum cmp value.summable
    rw [value.tsum_eq] at le
    exact le.trans ((div_le_iff₀ (epos n)).mpr (by simpa only [mul_comm] using! dyadic_chord r u v hu hv n))
  have threshold := le_of_tendsto limit (Filter.Eventually.of_forall bound_site)
  have M := ((mixed_log_series (complementLaw r u) (markComplement r u v) ci).sub
    (mixed_log_series (complementLaw r u) (markComplement r u u) ci)).mul_left (2*(r:ℝ))
  have repr : HasSum g (2*(r:ℝ)*(interaction (complementLaw r u) (markComplement r u v)-
      interaction (complementLaw r u) (markComplement r u u))) := by
    apply M.congr_fun
    intro j
    unfold g δ d b
    ring
  rwa [repr.tsum_eq] at threshold

private theorem siteCost_abs_le_inverse (a b : Factor) : |siteCost a b| ≤ (a:ℝ)⁻¹ := by
  have h₀ := normalizer_pos a b
  have h₁ : normalizer a b ≤ 1 := by unfold normalizer; nlinarith [mul_nonneg (sub_nonneg.mpr a.2.2) (sub_nonneg.mpr b.2.2)]
  have ha : (a:ℝ) ≤ normalizer a b := by unfold normalizer; nlinarith [mul_nonneg b.2.1.le (sub_nonneg.mpr a.2.2)]
  unfold siteCost
  rw [abs_of_nonneg (neg_nonneg.mpr (Real.log_nonpos h₀.le h₁)),← Real.log_inv]
  exact (show Real.log (normalizer a b)⁻¹ ≤ (normalizer a b)⁻¹ by linarith [Real.log_le_sub_one_of_pos (inv_pos.mpr h₀)]).trans ((inv_le_inv₀ h₀ a.2.1).mpr ha)

private theorem scaled_cost_abs_le_inverse (p q : Message) : |logCost (scaled p q)| ≤ (1-(p:ℝ))⁻¹ := by
  rw [abs_of_nonneg (logCost_nonneg _)]
  apply (logCost_le_inverse _).trans
  apply (inv_le_inv₀ (sub_pos.mpr (scaled p q).2.2) (sub_pos.mpr p.2.2)).mpr
  exact sub_le_sub_left (mul_le_of_le_one_right p.2.1 q.2.2.le) _

private theorem scaled_commute (p q : Message) : scaled p q=scaled q p := Subtype.ext (mul_comm _ _)

private theorem complement_cost_eq (a b : Factor) : logCost (scaled (signComplement a) (signComplement b)) = siteCost b a := by
  unfold logCost scaled signComplement siteCost normalizer
  dsimp
  congr 2
  ring


/-- Insert a new warning with an arbitrary finite-inverse law into an
independent, genuine SP field generated with the original warning law. -/
theorem arbitrary_mark_site_gain (k : ℕ) (hk : 2 < k) (α : ℝ≥0) (x z : Law) (hi : finiteInverse x)
    (hz : finiteInverse z) :
    let w := productLaw (k-1) (by omega) x
    let r := countRate k α
    interaction (complementLaw r w) (markComplement r w z)-poissonSite r w =
      interaction (update k hk α x) z := by
  let w := productLaw (k-1) (by omega) x
  let rate := countRate k α
  let ν := signLaw rate w
  let P : Measure Message := z
  let μ : Measure Factor := ν
  let ξ := (μ.prod μ).prod P
  let old (z : (Factor × Factor) × Message) := siteCost z.1.2 z.1.1
  let inc (z : (Factor × Factor) × Message) := logCost (scaled z.2 (root z.1.2 z.1.1))
  let rootSwap (ab : Factor × Factor) := root ab.2 ab.1
  have rootM : Measurable rootSwap := measurable_root.comp measurable_swap
  have hm : Measurable (fun ab : Message × Message => logCost (scaled ab.1 ab.2)) :=
    (show Measurable logCost by unfold logCost; fun_prop).comp measurable_scaled
  have insM : Measurable (fun ap : Factor × Message => signComplement (insert ap.1 ap.2)) := by
    apply measurable_signComplement.comp
    unfold insert; fun_prop
  have hw : finiteInverse w := finiteInverse_productLaw _ _ x hi
  have oldInt : Integrable old ξ := by
    have hb := ((sign_inverse rate w hw).1.comp_snd μ).comp_fst P
    apply hb.mono' (by apply Measurable.aestronglyMeasurable; unfold old siteCost normalizer; fun_prop)
    exact ae_of_all _ fun z => siteCost_abs_le_inverse z.1.2 z.1.1
  have incInt : Integrable inc ξ := by
    apply (hz.comp_snd (μ.prod μ)).mono' (by
      apply Measurable.aestronglyMeasurable
      exact hm.comp (measurable_snd.prodMk (rootM.comp measurable_fst)))
    exact ae_of_all _ fun z => scaled_cost_abs_le_inverse z.2 (root z.1.2 z.1.1)
  let J (v : Factor × (Factor × Message)) := logCost (scaled (signComplement v.1) (signComplement (insert v.2.1 v.2.2)))
  have aug : interaction (complementLaw rate w) (markComplement rate w z) = ∫ z, old z+inc z ∂ξ := by
    have hand : interaction (complementLaw rate w) (markComplement rate w z) = ∫ v, J v ∂μ.prod (μ.prod P) := by
      unfold interaction complementLaw markComplement
      simp only [ProbabilityMeasure.toMeasure_map,ProbabilityMeasure.toMeasure_prod,Measure.map_map measurable_signComplement measurable_markInsert,Function.comp_def]
      rw [Measure.map_prod_map _ _ measurable_signComplement insM,integral_map (measurable_signComplement.prodMap insM).aemeasurable hm.aestronglyMeasurable]
      rfl
    rw [hand,← (measurePreserving_prodAssoc μ μ P).integral_comp' J]
    apply integral_congr_ae
    apply ae_of_all
    intro z
    change logCost (scaled (signComplement z.1.1) (signComplement (insert z.1.2 z.2))) = siteCost z.1.2 z.1.1+logCost (scaled z.2 (root z.1.2 z.1.1))
    rw [complement_cost_eq]
    linarith only [site_increment z.1.2 z.1.1 z.2]
  have base : (∫ z, old z ∂ξ) = poissonSite rate w := by
    have h := integral_fun_fst (μ := μ.prod μ) (ν := P) (fun ab : Factor × Factor => siteCost ab.2 ab.1)
    have h' := integral_prod_swap (μ := μ) (ν := μ) (fun ab : Factor × Factor => siteCost ab.1 ab.2)
    calc _ = ∫ ab : Factor × Factor, siteCost ab.2 ab.1 ∂μ.prod μ := by
           simpa only [probReal_univ,one_smul] using h
         _ = _ := h'
  have mapped : (update k hk α x : Measure Message) = Measure.map rootSwap (μ.prod μ) := by
    change Measure.map (fun ab : Factor × Factor => root ab.1 ab.2) (μ.prod μ) = _
    have sw := (Measure.measurePreserving_swap (μ := μ) (ν := μ)).map_eq
    calc _ = Measure.map (fun ab : Factor × Factor => root ab.1 ab.2) (Measure.map Prod.swap (μ.prod μ)) := by rw [sw]
         _ = _ := Measure.map_map measurable_root measurable_swap
  have gain : (∫ z, inc z ∂ξ) = ∫ ab : Message × Message, logCost (scaled ab.1 ab.2) ∂(update k hk α x : Measure Message).prod P := by
    have m : (Measure.map rootSwap (μ.prod μ)).prod P = Measure.map (Prod.map rootSwap id) ξ := by
      simpa only [Measure.map_id] using Measure.map_prod_map (μ.prod μ) P rootM measurable_id
    rw [mapped,m,integral_map (rootM.prodMap measurable_id).aemeasurable hm.aestronglyMeasurable]
    apply integral_congr_ae
    exact ae_of_all _ fun z => congrArg logCost (scaled_commute _ _)
  change interaction (complementLaw rate w) (markComplement rate w z)-poissonSite rate w = _
  rw [aug,integral_add oldInt incInt,base,add_sub_cancel_left]
  exact gain



/-- The actual score has a variational lower bound, with no hypotheses
other than finite inverse moments of the two input laws. -/
theorem variational_score_gain (k : ℕ) (hk : 2 < k) (α : ℝ≥0) (x y : Law)
    (hx : finiteInverse x) (hy : finiteInverse y) :
    let d := update k hk α x
    (α:ℝ)*((∑' j, momentGap k d x j)-(∑' j, momentGap k d y j)) ≤
      score k hk α y-score k hk α x := by
  let r := countRate k α
  let w (a : Law) := productLaw (k-1) (by omega) a
  have hu := finiteInverse_productLaw (k-1) (by omega) x hx
  have hv := finiteInverse_productLaw (k-1) (by omega) y hy
  have tan := warning_site_tangent r (w x) (w y) hu hv
  have cu := arbitrary_mark_site_gain k hk α x (w x) hx hu
  have cv := arbitrary_mark_site_gain k hk α x (w y) hx hv
  apply score_gain_of_site_tangent k hk α x y hx hy
  have eqn : interaction (complementLaw r (w x)) (markComplement r (w x) (w y))-
      interaction (complementLaw r (w x)) (markComplement r (w x) (w x)) =
      interaction (update k hk α x) (w y)-interaction (update k hk α x) (w x) := by
    change interaction (complementLaw r (w x)) (markComplement r (w x) (w x))-poissonSite r (w x)=_ at cu
    change interaction (complementLaw r (w x)) (markComplement r (w x) (w y))-poissonSite r (w x)=_ at cv
    linarith only [cu,cv]
  rw [eqn] at tan
  exact tan

/-- Every genuine SP step from a nonfixed law with finite inverse moment
strictly increases its score at a positive density. -/
theorem score_strict_ascent (k : ℕ) (hk : 2 < k) (α : ℝ≥0) (ha : 0 < α) (x : Law)
    (hx : finiteInverse x) (hdiff : update k hk α x ≠ x) :
    score k hk α x < score k hk α (update k hk α x) := by
  let d := update k hk α x
  have hi := (inverse_update k hk α x hx).1
  have gain := variational_score_gain k hk α x d hx hi
  have pos := momentGap_sum_pos (by omega : 2 ≤ k) hi hx hdiff
  have diag : (∑' j, momentGap k d d j)=0 := by simp [momentGap,powerGap]
  change (α:ℝ)*((∑' j, momentGap k d x j)-(∑' j, momentGap k d d j)) ≤ _ at gain
  rw [diag,sub_zero] at gain
  exact sub_pos.mp ((mul_pos (show 0 < (α:ℝ) from ha) pos).trans_le gain)


/-- At a fixed law, the variational inequality bounds the excess over any
trial by its coordinatewise tangent gaps at that trial. -/
theorem fixed_trial_score_gap (k : ℕ) (hk : 2 < k) (α : ℝ≥0) (η x : Law)
    (hη : finiteInverse η) (hx : finiteInverse x) (fixed : update k hk α η=η) :
    score k hk α η-score k hk α x ≤ (α:ℝ)*(∑' j, momentGap k η x j) := by
  have h := variational_score_gain k hk α η x hη hx
  dsimp only at h
  rw [fixed,show (∑' j, momentGap k η η j)=0 by simp [momentGap,powerGap]] at h
  linarith only [h]

theorem capped_trial_score_gap (n : ℕ) (hk : 2 < n+2) (α : ℝ≥0) (η x : Law)
    (hη : finiteInverse η) (hx : finiteInverse x) (fixed : update (n+2) hk α η=η)
    (u : ℕ → ℝ) (caps : ∀ j, moment x (j+1) ≤ u j ∧ moment η (j+1) ≤ u j)
    (weightSum : Summable (fun j : ℕ => (u j)^n/(j+1:ℕ))) :
    score (n+2) hk α η-score (n+2) hk α x ≤
      ((n+2:ℕ):ℝ)*((n+1:ℕ):ℝ)/2*(α:ℝ)*squaredDistance (fun j : ℕ => (u j)^n/(j+1:ℕ)) η x := by
  let w (j : ℕ) := (u j)^n/(j+1:ℕ)
  let c := ((n+2:ℕ):ℝ)*((n+1:ℕ):ℝ)/2
  have wn (j : ℕ) : 0 ≤ w j := div_nonneg (pow_nonneg ((moment_nonneg x _).trans (caps j).1) _) (by positivity)
  have bounded (j : ℕ) : (moment η (j+1)-moment x (j+1))^2 ≤ 1 := by
    have a := unit_moment η (j+1)
    have b := unit_moment x (j+1)
    have ap := moment_nonneg η (j+1)
    have bp := moment_nonneg x (j+1)
    nlinarith only [mul_nonneg (show 0 ≤ 1+(moment η (j+1)-moment x (j+1)) by linarith)
      (show 0 ≤ 1-(moment η (j+1)-moment x (j+1)) by linarith)]
  have series := Summable.of_nonneg_of_le (fun j => mul_nonneg (wn j) (sq_nonneg (moment η (j+1)-moment x (j+1))))
    (fun j => mul_le_of_le_one_right (wn j) (bounded j)) weightSum
  have cmp (j : ℕ) : momentGap (n+2) η x j ≤ c*(w j*(moment η (j+1)-moment x (j+1))^2) := by
    apply (div_le_div_of_nonneg_right
      (powerGap_le_quadratic n (moment_nonneg η (j+1)) (moment_nonneg x (j+1)) (caps j).2 (caps j).1) (by positivity : 0 ≤ ((j+1:ℕ):ℝ))).trans_eq
    unfold c w
    ring
  have h := (momentGap_summable (n+2) (by omega) η x hη hx).tsum_le_tsum cmp (series.mul_left c)
  rw [tsum_mul_left] at h
  exact (fixed_trial_score_gap (n+2) hk α η x hη hx fixed).trans
    ((mul_le_mul_of_nonneg_left h α.coe_nonneg).trans_eq (by unfold squaredDistance c w; ring))

/-- Retain the first term in the score gain of a genuine SP iteration. -/
theorem first_moment_trial_lower (k : ℕ) (hk : 2 < k) (α : ℝ≥0) (x : Law) (hx : finiteInverse x) :
    (α:ℝ)*powerGap k (moment (update k hk α x) 1) (moment x 1) ≤
      score k hk α (update k hk α x)-score k hk α x := by
  let d := update k hk α x
  have hi := (inverse_update k hk α x hx).1
  have hu := (momentGap_summable k (by omega) d x hi hx).le_tsum 0
    (fun j _ => div_nonneg (powerGap_nonneg k (moment_nonneg _ _) (moment_nonneg _ _)) (by positivity))
  simp only [momentGap,zero_add,Nat.cast_one,div_one] at hu
  have hs := variational_score_gain k hk α x d hx hi
  change (α:ℝ)*((∑' j, momentGap k d x j)-(∑' j, momentGap k d d j)) ≤ _ at hs
  rw [show (∑' j, momentGap k d d j)=0 by simp [momentGap,powerGap],sub_zero] at hs
  exact (mul_le_mul_of_nonneg_left hu α.coe_nonneg).trans hs


private def momentDiff (x y : Law) (j : ℕ) : ℝ := moment x (j+1)-moment y (j+1)

def momentDistance (w : ℕ → ℝ) (x y : Law) : ℝ := √(squaredDistance w x y)

private theorem momentDiff_abs (x y : Law) (j : ℕ) : |momentDiff x y j| ≤ 1 := by
  have ub (z : Law) : moment z (j+1) ≤ 1 := by apply (moment_antitone z (Nat.zero_le _)).trans; simp [moment]
  unfold momentDiff
  exact abs_le.mpr ⟨by linarith only [ub y,moment_nonneg x (j+1)],by linarith only [ub x,moment_nonneg y (j+1)]⟩

private theorem mixed_distance_summable {w : ℕ → ℝ} (hp : ∀ j, 0 ≤ w j) (hs : Summable w) (x y z t : Law) :
    Summable (fun j => w j*|momentDiff x y j| *|momentDiff z t j|) := by
  apply Summable.of_nonneg_of_le (fun j => mul_nonneg (mul_nonneg (hp j) (abs_nonneg _)) (abs_nonneg _)) _ hs
  intro j
  exact (mul_le_of_le_one_right (mul_nonneg (hp j) (abs_nonneg _)) (momentDiff_abs z t j)).trans
    (mul_le_of_le_one_right (hp j) (momentDiff_abs x y j))

private theorem squared_distance_summable {w : ℕ → ℝ} (hp : ∀ j, 0 ≤ w j) (hs : Summable w) (x y : Law) :
    Summable (fun j => w j*(momentDiff x y j)^2) := by
  apply (mixed_distance_summable hp hs x y x y).congr
  intro j
  rw [mul_assoc,←sq,sq_abs]

private theorem weighted_cauchy {w : ℕ → ℝ} (hp : ∀ j, 0 ≤ w j) (hs : Summable w) (x y z t : Law) :
    (∑' j, w j*|momentDiff x y j| *|momentDiff z t j|) ≤ momentDistance w x y*momentDistance w z t := by
  let A (j : ℕ) := w j*(momentDiff x y j)^2
  let B (j : ℕ) := w j*(momentDiff z t j)^2
  have a (j : ℕ) : 0 ≤ A j := mul_nonneg (hp _) (sq_nonneg _)
  have b (j : ℕ) : 0 ≤ B j := mul_nonneg (hp _) (sq_nonneg _)
  have val (j : ℕ) : √(A j)*√(B j)=w j*|momentDiff x y j| *|momentDiff z t j| := by
    rw [show √(A j)=√(w j)*|momentDiff x y j| by simp [A,Real.sqrt_mul (hp j),Real.sqrt_sq_eq_abs],
        show √(B j)=√(w j)*|momentDiff z t j| by simp [B,Real.sqrt_mul (hp j),Real.sqrt_sq_eq_abs]]
    calc _ = (√(w j))^2*|momentDiff x y j| *|momentDiff z t j| := by ring
         _ = _ := by rw [Real.sq_sqrt (hp j)]
  have hA : Tendsto (fun n => ∑ j ∈ Finset.range n, A j) atTop (𝓝 (squaredDistance w x y)) :=
    (squared_distance_summable hp hs x y).hasSum.tendsto_sum_nat
  have hB : Tendsto (fun n => ∑ j ∈ Finset.range n, B j) atTop (𝓝 (squaredDistance w z t)) :=
    (squared_distance_summable hp hs z t).hasSum.tendsto_sum_nat
  have h := (hA.sqrt).mul hB.sqrt
  apply le_of_tendsto_of_tendsto' (mixed_distance_summable hp hs x y z t).hasSum.tendsto_sum_nat h
  intro n
  simpa only [val] using Real.sum_sqrt_mul_sqrt_le (Finset.range n) a b

private theorem momentDistance_sq {w : ℕ → ℝ} (hp : ∀ j, 0 ≤ w j) (x y : Law) :
    momentDistance w x y ^ 2 = squaredDistance w x y :=
  Real.sq_sqrt (tsum_nonneg fun j => mul_nonneg (hp j) (sq_nonneg _))

theorem momentDistance_triangle {w : ℕ → ℝ} (hp : ∀ j, 0 ≤ w j) (hs : Summable w) (x y z : Law) :
    momentDistance w x z ≤ momentDistance w x y+momentDistance w y z := by
  have plus := ((squared_distance_summable hp hs x y).hasSum.add (squared_distance_summable hp hs y z).hasSum).add
    ((mixed_distance_summable hp hs x y y z).hasSum.mul_left 2)
  have le (j : ℕ) : w j*(momentDiff x z j)^2 ≤ (w j*(momentDiff x y j)^2+w j*(momentDiff y z j)^2)+2*(w j*|momentDiff x y j| *|momentDiff y z j|) := by
    have e : momentDiff x z j=momentDiff x y j+momentDiff y z j := by unfold momentDiff; ring
    have cross := (le_abs_self (momentDiff x y j*momentDiff y z j)).trans_eq (abs_mul _ _)
    have m := mul_le_mul_of_nonneg_left cross (hp j)
    rw [e]
    linarith only [m]
  have ts := (squared_distance_summable hp hs x z).tsum_le_tsum le plus.summable
  rw [plus.tsum_eq] at ts
  change squaredDistance w x z ≤ squaredDistance w x y+squaredDistance w y z+2*(∑' j,w j*|momentDiff x y j| *|momentDiff y z j|) at ts
  have cauchy := weighted_cauchy hp hs x y y z
  have sq : momentDistance w x z^2 ≤ (momentDistance w x y+momentDistance w y z)^2 := by
    nlinarith only [ts,cauchy,momentDistance_sq hp x z,momentDistance_sq hp x y,momentDistance_sq hp y z]
  exact le_of_pow_le_pow_left₀ (by decide : 2 ≠ 0) (add_nonneg (Real.sqrt_nonneg _) (Real.sqrt_nonneg _)) sq

private theorem momentDistance_comm (w : ℕ → ℝ) (x y : Law) : momentDistance w x y = momentDistance w y x := by
  unfold momentDistance squaredDistance
  congr 1
  apply tsum_congr
  intro j
  ring

theorem mixedWarnings_moment (x y : Law) (s : Icc (0:ℝ) 1) (j : ℕ) :
    moment (mixedWarnings x y s) j=(1-(s:ℝ))*moment x j+(s:ℝ)*moment y j :=
  mixedWarnings_integral x y s _ (integrable_monomial x j) (integrable_monomial y j)

private theorem segment_distance (w : ℕ → ℝ) (x y : Law) (s : Icc (0:ℝ) 1) :
    momentDistance w (mixedWarnings x y s) x=(s:ℝ)*momentDistance w x y ∧
    momentDistance w (mixedWarnings x y s) y=(1-(s:ℝ))*momentDistance w x y := by
  have eqn (z : Law) (p : ℝ) (p₀ : 0 ≤ p) (e : ∀ j, (momentDiff (mixedWarnings x y s) z j)^2=p^2*(momentDiff x y j)^2) :
      momentDistance w (mixedWarnings x y s) z=p*momentDistance w x y := by
    unfold momentDistance
    have distEq : squaredDistance w (mixedWarnings x y s) z=p^2*squaredDistance w x y := by
      unfold squaredDistance
      rw [←tsum_mul_left]
      apply tsum_congr
      intro j
      change w j*(momentDiff (mixedWarnings x y s) z j)^2=p^2*(w j*(momentDiff x y j)^2)
      rw [e]; ring
    rw [distEq,Real.sqrt_mul (sq_nonneg p),Real.sqrt_sq p₀]
  constructor
  · apply eqn x s s.2.1
    intro j; unfold momentDiff; rw [mixedWarnings_moment]; ring
  · apply eqn y (1-(s:ℝ)) (sub_nonneg.mpr s.2.2)
    intro j; unfold momentDiff; rw [mixedWarnings_moment]; ring

private theorem power_secant (n : ℕ) {a b u : ℝ}
    (ha : 0 ≤ a) (hb : 0 ≤ b) (au : a ≤ u) (bu : b ≤ u) :
    |a^(n+1)-b^(n+1)| ≤ ((n+1:ℕ):ℝ)*u^n*|a-b| := by
  have hu := ha.trans au
  induction n with
  | zero => simp
  | succ n ih =>
    have eqn : a^(n+1+1)-b^(n+1+1)=a*(a^(n+1)-b^(n+1))+b^(n+1)*(a-b) := by ring
    rw [eqn]
    apply (abs_add_le _ _).trans
    rw [abs_mul,abs_mul,abs_of_nonneg ha,abs_of_nonneg (pow_nonneg hb _)]
    have h₁ := mul_le_mul au ih (abs_nonneg _) hu
    have h₂ := mul_le_mul_of_nonneg_right (pow_le_pow_left₀ hb bu (n+1)) (abs_nonneg (a-b))
    refine (add_le_add h₁ h₂).trans_eq ?_
    push_cast; rw [pow_succ]; ring

private theorem oriented_powerGap (n : ℕ) {a x y u : ℝ}
    (hx : 0 ≤ x) (hy : 0 ≤ y) (xu : x ≤ u) (yu : y ≤ u) :
    powerGap (n+2) a x-powerGap (n+2) a y ≤
      ((n+2:ℕ):ℝ)*((n+1:ℕ):ℝ)/2*u^n*((y-x)^2+2*|y-x| *|a-y|) := by
  have iden : powerGap (n+2) a x-powerGap (n+2) a y=
      powerGap (n+2) y x+((n+2:ℕ):ℝ)*(y^(n+1)-x^(n+1))*(a-y) := by
    unfold powerGap
    rw [show n+2-1=n+1 by omega,pow_succ y (n+1)]
    push_cast; ring
  have h₁ := powerGap_le_quadratic n hy hx yu xu
  have est := (le_abs_self ((y^(n+1)-x^(n+1))*(a-y))).trans ((abs_mul _ _).le.trans
    (mul_le_mul_of_nonneg_right (power_secant n hy hx yu xu) (abs_nonneg _)))
  have h₂ := mul_le_mul_of_nonneg_left est (show 0 ≤ ((n+2:ℕ):ℝ) by positivity)
  rw [iden]
  linarith only [h₁,h₂]

/-- One step of a score comparison bounded by the distance between the
two inputs and the residual of the input at the upper end. -/
theorem trial_secant_upper (n : ℕ) (hk : 2 < n+2) (α : ℝ≥0) (x y : Law)
    (hx : finiteInverse x) (hy : finiteInverse y) (u : ℕ → ℝ)
    (cap : ∀ j, moment x (j+1) ≤ u j ∧ moment y (j+1) ≤ u j)
    (ws : Summable (fun j : ℕ => (u j)^n/(j+1:ℕ))) :
    let w (j : ℕ) := (u j)^n/(j+1:ℕ)
    score (n+2) hk α y-score (n+2) hk α x ≤
      (((n+2:ℕ):ℝ)*((n+1:ℕ):ℝ)/2*(α:ℝ))*
        (momentDistance w y x^2+2*momentDistance w y x*momentDistance w (update (n+2) hk α y) y) := by
  let w (j : ℕ) := (u j)^n/(j+1:ℕ)
  let d := update (n+2) hk α y
  let C := ((n+2:ℕ):ℝ)*((n+1:ℕ):ℝ)/2
  have C₀ : 0 ≤ C := by dsimp [C]; positivity
  have wt (j : ℕ) : 0 ≤ w j := div_nonneg (pow_nonneg ((moment_nonneg x _).trans (cap j).1) _) (by positivity)
  have hi := (inverse_update _ hk α y hy).1
  have gain := variational_score_gain _ hk α y x hy hx
  have gsum := (momentGap_summable _ (by omega : 2 ≤ n+2) d x hi hx).hasSum.sub
    (momentGap_summable _ (by omega : 2 ≤ n+2) d y hi hy).hasSum
  have major := (((squared_distance_summable wt ws y x).hasSum.add
    ((mixed_distance_summable wt ws y x d y).hasSum.mul_left 2))).mul_left C
  have cmp (j : ℕ) : momentGap (n+2) d x j-momentGap (n+2) d y j ≤
      C*(w j*(momentDiff y x j)^2+2*(w j*|momentDiff y x j| *|momentDiff d y j|)) := by
    unfold momentGap
    rw [←sub_div]
    have h := oriented_powerGap n (a := moment d (j+1)) (moment_nonneg x _) (moment_nonneg y _) (cap j).1 (cap j).2
    refine (div_le_div_of_nonneg_right h (by positivity : 0 ≤ ((j+1:ℕ):ℝ))).trans_eq ?_
    unfold w C momentDiff
    ring
  have bound := gsum.summable.tsum_le_tsum cmp major.summable
  rw [gsum.tsum_eq,major.tsum_eq] at bound
  have cross := weighted_cauchy wt ws y x d y
  change (α:ℝ)*((∑' j, momentGap (n+2) d y j)-(∑' j, momentGap (n+2) d x j)) ≤ _ at gain
  have M := mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left cross C₀) α.coe_nonneg
  have A := mul_le_mul_of_nonneg_left bound α.coe_nonneg
  change _ ≤ (C*(α:ℝ))*(momentDistance w y x^2+2*momentDistance w y x*momentDistance w d y)
  rw [momentDistance_sq wt]
  change (α:ℝ)*((∑' j, momentGap (n+2) d x j)-(∑' j, momentGap (n+2) d y j)) ≤
    (α:ℝ)*(C*(squaredDistance w y x+2*(∑' j, w j*|momentDiff y x j| *|momentDiff d y j|))) at A
  linarith only [gain,A,M]



/-- Quantitative variational estimate by iterating damped SP steps, then
taking the damping parameter to zero. All constants are explicit. -/
private theorem damped_budget {X : Type*} {K : Set X} (E R : X → ℝ) {C q : ℝ}
    (cpos : 0 ≤ C) (qpos : 0 ≤ q) (qlt : q < 1) (rpos : ∀ x, 0 ≤ R x)
    (coarse : ∃ L₀ ≥ 0, ∀ x ∈ K, E x ≤ L₀*(R x)^2)
    (step : ∀ x ∈ K, ∀ h ∈ Ioc (0:ℝ) 1, ∃ y ∈ K,
      R y ≤ (1-h*(1-q))*R x ∧
      E x-E y ≤ C*(h^2+2*h*(1-h*(1-q)))*(R x)^2) :
    ∀ x ∈ K, E x ≤ C/(1-q)*(R x)^2 := by
  obtain ⟨L₀,hL₀,rough⟩ := coarse
  have c : 0 < 1-q := sub_pos.mpr qlt
  let a (h : ℝ) := 1-h*(1-q)
  let L (h : ℝ) := C*(h+2*a h)/((1-q)*(1+a h))
  have bound (h : ℝ) (hh : h ∈ Ioc (0:ℝ) 1) (x : X) (hx : x ∈ K) : E x ≤ L h*(R x)^2 := by
    have ap : 0 ≤ a h := by
      unfold a; linarith only [mul_le_mul_of_nonneg_right hh.2 c.le,qpos]
    have al : a h < 1 := sub_lt_self _ (mul_pos hh.1 c)
    have La : 0 ≤ L h := div_nonneg (mul_nonneg cpos (by linarith only [hh.1,ap])) (mul_nonneg c.le (by linarith only [ap]))
    have key : L h*(a h)^2 + C*(h^2+2*h*a h) = L h := by
      unfold L
      field_simp [c.ne',(by linarith only [ap] : 1+a h ≠ 0)]
      unfold a
      ring
    have iterate (n : ℕ) (x : X) (hx : x ∈ K) : E x ≤ (L h+L₀*((a h)^2)^n)*(R x)^2 := by
      induction n generalizing x with
      | zero =>
        rw [pow_zero,mul_one]
        linarith only [rough x hx,mul_nonneg La (sq_nonneg (R x))]
      | succ n ih =>
        obtain ⟨y,hy,stop,inc⟩ := step x hx h hh
        change R y ≤ a h*R x at stop
        change E x-E y ≤ C*(h^2+2*h*a h)*(R x)^2 at inc
        have sq := pow_le_pow_left₀ (rpos y) stop 2
        have fac : 0 ≤ L h+L₀*((a h)^2)^n := add_nonneg La (mul_nonneg hL₀ (pow_nonneg (sq_nonneg _) _))
        have val := (ih y hy).trans (mul_le_mul_of_nonneg_left sq fac)
        rw [pow_succ]
        linarith only [inc,val,congrArg (·*(R x)^2) key]
    have hp : a h^2 < 1 := by nlinarith only [mul_pos (sub_pos.mpr al) (show 0 < 1+a h by linarith only [ap])]
    have lim := tendsto_pow_atTop_nhds_zero_of_lt_one (sq_nonneg (a h)) hp
    have conv := (tendsto_const_nhds (x := L h) |>.add (lim.const_mul L₀)).mul_const ((R x)^2)
    simpa only [mul_zero,add_zero] using ge_of_tendsto conv (Eventually.of_forall fun n => iterate n x hx)
  intro x hx
  let H (n : ℕ) := (1/2:ℝ)^n
  have Hp (n : ℕ) : H n ∈ Ioc (0:ℝ) 1 := ⟨pow_pos (by norm_num) _,pow_le_one₀ (by norm_num) (by norm_num)⟩
  have Hlim : Tendsto H atTop (𝓝 0) := tendsto_pow_atTop_nhds_zero_of_lt_one (by norm_num) (by norm_num)
  have acont : Continuous a := by unfold a; fun_prop
  have nz : (1-q)*(1+a 0) ≠ 0 := by simp [a, c.ne']
  have Lcont : ContinuousAt L 0 := ((continuous_const.mul (continuous_id.add (continuous_const.mul acont))).continuousAt).div
    ((continuous_const.mul (continuous_const.add acont)).continuousAt) nz
  have fin := ge_of_tendsto ((Lcont.tendsto.comp Hlim).mul_const ((R x)^2))
    (Eventually.of_forall fun n => bound (H n) (Hp n) x hx)
  have Leq : L 0=C/(1-q) := by unfold L a; field_simp [c.ne']; ring
  rwa [Leq] at fin


/-- Sharp residual budget. Damping permits a direct telescoping proof
from the score secant and contraction, with no differentiability
assumption on the family of SP iterates. -/
theorem trial_residual_budget (n : ℕ) (hk : 2 < n+2) (α : ℝ≥0) (K : Set Law)
    (u : ℕ → ℝ) (ws : Summable (fun j : ℕ => (u j)^n/(j+1:ℕ)))
    (cap : ∀ x ∈ K, finiteInverse x ∧ ∀ j, moment x (j+1) ≤ u j)
    (η : Law) (hη : η ∈ K) (fixed : update (n+2) hk α η=η)
    (invariant : MapsTo (update (n+2) hk α) K K)
    (segment : ∀ x ∈ K, ∀ y ∈ K, ∀ s : Icc (0:ℝ) 1, mixedWarnings x y s ∈ K)
    (q : ℝ) (q₀ : 0 ≤ q) (q₁ : q < 1)
    (contr : let w (j : ℕ) := (u j)^n/(j+1:ℕ)
             ∀ x ∈ K, ∀ y ∈ K, momentDistance w (update (n+2) hk α x) (update (n+2) hk α y) ≤
               q*momentDistance w x y) :
    ∀ x ∈ K, score (n+2) hk α η-score (n+2) hk α x ≤
      (((n+2:ℕ):ℝ)*((n+1:ℕ):ℝ)/2*(α:ℝ))/(1-q)*
        squaredDistance (fun j : ℕ => (u j)^n/(j+1:ℕ)) (update (n+2) hk α x) x := by
  let T := update (n+2) hk α
  let Γ := score (n+2) hk α
  let w (j : ℕ) := (u j)^n/(j+1:ℕ)
  let D := momentDistance w
  let R (x : Law) := D (T x) x
  let E (x : Law) := Γ η-Γ x
  let C := ((n+2:ℕ):ℝ)*((n+1:ℕ):ℝ)/2*(α:ℝ)
  have C₀ : 0 ≤ C := by dsimp [C]; positivity
  have cp : 0 < 1-q := sub_pos.mpr q₁
  have wp (j : ℕ) : 0 ≤ w j :=
    div_nonneg (pow_nonneg ((moment_nonneg η _).trans ((cap η hη).2 j)) _) (by positivity)
  have pos (x : Law) : 0 ≤ R x := Real.sqrt_nonneg _
  have con (x : Law) (hx : x ∈ K) (y : Law) (hy : y ∈ K) : D (T x) (T y) ≤ q*D x y := contr x hx y hy
  have coarse (x : Law) (hx : x ∈ K) : E x ≤ (C/(1-q)^2)*(R x)^2 := by
    have compare := capped_trial_score_gap n hk α η x (cap η hη).1 (cap x hx).1 fixed u
      (fun j => ⟨(cap x hx).2 j,(cap η hη).2 j⟩) ws
    have estimate := con η hη x hx
    rw [show T η=η from fixed] at estimate
    have triangle : D η x ≤ D η (T x)+R x := momentDistance_triangle wp ws η (T x) x
    have scaled : D η x ≤ R x/(1-q) :=
      (le_div_iff₀ cp).mpr (by linarith only [estimate,triangle])
    have pows := pow_le_pow_left₀ (show 0 ≤ D η x from Real.sqrt_nonneg _) scaled 2
    change E x ≤ C*squaredDistance w η x at compare
    have hsq : squaredDistance w η x=(D η x)^2 := (momentDistance_sq wp η x).symm
    rw [hsq] at compare
    exact compare.trans ((mul_le_mul_of_nonneg_left pows C₀).trans_eq (by rw [div_pow]; ring))
  have smaller (x : Law) (hx : x ∈ K) (h : ℝ) (hh : h ∈ Ioc (0:ℝ) 1) :
      ∃ y ∈ K, R y ≤ (1-h*(1-q))*R x ∧ E x-E y ≤ C*(h^2+2*h*(1-h*(1-q)))*(R x)^2 := by
    let s : Icc (0:ℝ) 1 := ⟨h,hh.1.le,hh.2⟩
    let y := mixedWarnings x (T x) s
    have hy := segment x hx (T x) (invariant hx) s
    have ed := segment_distance w x (T x) s
    rw [momentDistance_comm w x (T x)] at ed
    have ex : D y x=h*R x := ed.1
    have ey : D y (T x)=(1-h)*R x := ed.2
    have ey' : D (T x) y=(1-h)*R x := (momentDistance_comm w _ _).trans ey
    have ty := con y hy x hx
    have tr : R y ≤ D (T y) (T x)+D (T x) y := momentDistance_triangle wp ws (T y) (T x) y
    rw [ex] at ty
    rw [ey'] at tr
    have ry : R y ≤ (1-h*(1-q))*R x := by linarith only [ty,tr]
    refine ⟨y,hy,ry,?_⟩
    have raw := trial_secant_upper n hk α x y (cap x hx).1 (cap _ hy).1 u
      (fun j => ⟨(cap x hx).2 j,(cap _ hy).2 j⟩) ws
    change Γ y-Γ x ≤ C*((D y x)^2+2*D y x*R y) at raw
    rw [ex] at raw
    have cross := mul_le_mul_of_nonneg_left ry (show 0 ≤ C*(2*(h*R x)) from mul_nonneg C₀ (mul_nonneg (by norm_num) (mul_nonneg hh.1.le (pos x))))
    change (Γ η-Γ x)-(Γ η-Γ y) ≤ _
    linarith only [raw,cross]
  intro x hx
  have h := damped_budget E R C₀ q₀ q₁ pos ⟨C/(1-q)^2,div_nonneg C₀ (sq_nonneg _),coarse⟩ smaller x hx
  have s : R x^2=squaredDistance w (T x) x := momentDistance_sq wp _ _
  rwa [s] at h


theorem mixedWarnings_inverse (x y : Law) (s : Icc (0:ℝ) 1) (hx : finiteInverse x) (hy : finiteInverse y) :
    inverseMoment (mixedWarnings x y s)=(1-(s:ℝ))*inverseMoment x+(s:ℝ)*inverseMoment y :=
  mixedWarnings_integral x y s _ hx hy

/-- The actual common class is convex under mixing of laws. -/
theorem Common.mixed_mem (k : ℕ) (x y : Law) (s : Icc (0:ℝ) 1) (hx : Common.inClass k x) (hy : Common.inClass k y) :
    Common.inClass k (mixedWarnings x y s) := by
  have upper (a b c : ℝ) (ha : a ≤ c) (hb : b ≤ c) : (1-(s:ℝ))*a+(s:ℝ)*b ≤ c := by
    linarith only [mul_le_mul_of_nonneg_left ha (sub_nonneg.mpr s.2.2),mul_le_mul_of_nonneg_left hb s.2.1]
  have lower (a b c : ℝ) (ha : c ≤ a) (hb : c ≤ b) : c ≤ (1-(s:ℝ))*a+(s:ℝ)*b := by
    linarith only [mul_le_mul_of_nonneg_left ha (sub_nonneg.mpr s.2.2),mul_le_mul_of_nonneg_left hb s.2.1]
  have mom (j : ℕ) : moment (mixedWarnings x y s) j=(1-(s:ℝ))*moment x j+(s:ℝ)*moment y j :=
    mixedWarnings_integral x y s _ (integrable_monomial x j) (integrable_monomial y j)
  refine ⟨?_,?_,mixedWarnings_finite x y s hx.2.2.1 hy.2.2.1,?_⟩
  · rw [mom]; exact lower _ _ _ hx.1 hy.1
  · intro h hh; rw [mom]; exact upper _ _ _ (hx.2.1 h hh) (hy.2.1 h hh)
  · rw [mixedWarnings_inverse x y s hx.2.2.1 hy.2.2.1]
    exact upper _ _ _ hx.2.2.2 hy.2.2.2


theorem momentDistance_contracts_of_sq (w : ℕ → ℝ) (q : ℝ) (hq : 0 ≤ q) (a b x y : Law)
    (ineq : squaredDistance w a b ≤ q^2*squaredDistance w x y) :
    momentDistance w a b ≤ q*momentDistance w x y := by
  exact (Real.sqrt_le_sqrt ineq).trans_eq (by unfold momentDistance; rw [Real.sqrt_mul (sq_nonneg q),Real.sqrt_sq hq])

/-- The residual estimate in the manuscript's parameter k. -/
theorem trial_residual_budget_k (k : ℕ) (hk : 2 < k) (α : ℝ≥0) (K : Set Law)
    (u : ℕ → ℝ) (ws : Summable (fun j : ℕ => (u j)^(k-2)/(j+1:ℕ)))
    (cap : ∀ x ∈ K, finiteInverse x ∧ ∀ j, moment x (j+1) ≤ u j)
    (η : Law) (hη : η ∈ K) (fixed : update k hk α η=η)
    (invariant : MapsTo (update k hk α) K K)
    (segment : ∀ x ∈ K, ∀ y ∈ K, ∀ s : Icc (0:ℝ) 1, mixedWarnings x y s ∈ K)
    (q : ℝ) (q₀ : 0 ≤ q) (q₁ : q < 1)
    (contr : let w (j : ℕ) := (u j)^(k-2)/(j+1:ℕ)
             ∀ x ∈ K, ∀ y ∈ K, squaredDistance w (update k hk α x) (update k hk α y) ≤
               q^2*squaredDistance w x y) :
    ∀ x ∈ K, score k hk α η-score k hk α x ≤
      ((k:ℝ)*((k-1:ℕ):ℝ)/2*(α:ℝ))/(1-q)*
        squaredDistance (fun j : ℕ => (u j)^(k-2)/(j+1:ℕ)) (update k hk α x) x := by
  obtain ⟨n,rfl⟩ : ∃ n, k=n+2 := ⟨k-2,by omega⟩
  simp only [Nat.add_sub_cancel,show n+2-1=n+1 by omega] at ws contr ⊢
  exact trial_residual_budget n hk α K u ws cap η hη fixed invariant segment q q₀ q₁
    (fun x hx y hy => momentDistance_contracts_of_sq _ _ q₀ _ _ _ _ (contr x hx y hy))

end SurveyPropagation
