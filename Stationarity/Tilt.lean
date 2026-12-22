module
public import Mathlib.Analysis.Calculus.Deriv.Mul
public import Mathlib.Analysis.Calculus.Deriv.Add
public import Mathlib.MeasureTheory.Integral.Prod
public import Mathlib.Analysis.Calculus.Deriv.Inv
public import Mathlib.Analysis.MeanInequalities
public import Mathlib.MeasureTheory.Integral.Bochner.Basic
public import Mathlib.Tactic.FieldSimp
public import Mathlib.Tactic.Linarith
public import Mathlib.Tactic.Ring
public import Mathlib.Tactic.Positivity
@[expose] public section


/-!
# One marked input and the actual change of likelihood

Proposition B.4, "Reusing the tree estimate". All background randomness
and the sign-dependent multiplicities may be included in the measure μ.
The denominator in the likelihood ratio is evaluated at the prior.
-/

namespace Stationarity
open MeasureTheory
noncomputable section

structure Mobius where
  a : ℝ
  b : ℝ
  c : ℝ
  d : ℝ

/-- A three-quarter and one-quarter geometric mean. -/
def geom (x y : ℝ) : ℝ := x ^ (3/4:ℝ) * y ^ (1/4:ℝ)

/-- The displacement at a marked input before changing its likelihood. -/
def displacement (h : ℝ → ℝ) (t y : ℝ) : ℝ := (y-t)^2 * geom (h t) (h y)

theorem geom_nonneg {x y : ℝ} (hx : 0 ≤ x) (hy : 0 ≤ y) : 0 ≤ geom x y :=
  mul_nonneg (Real.rpow_nonneg hx _) (Real.rpow_nonneg hy _)

theorem geom_fourth {x y : ℝ} (hx : 0 ≤ x) (hy : 0 ≤ y) :
    (geom x y)^4 = x^3 * y := by
  unfold geom
  rw [mul_pow, ← Real.rpow_mul_natCast hx, ← Real.rpow_mul_natCast hy,
    show (3/4:ℝ)*(↑(4:ℕ)) = ↑(3:ℕ) by norm_num,
    show (1/4:ℝ)*(↑(4:ℕ)) = 1 by norm_num, Real.rpow_natCast, Real.rpow_one]

namespace Mobius
variable (f : Mobius) {t y : ℝ}
def den (t : ℝ) := f.c * t + f.d
def eval (t : ℝ) := (f.a * t + f.b) / f.den t
def det := f.a * f.d - f.b * f.c
def tilt (t y : ℝ) := f.den y / f.den t
def response (h : ℝ → ℝ) (t : ℝ) := (deriv f.eval t)^2 * h (f.eval t)

theorem hasDerivAt (ht : f.den t ≠ 0) :
    HasDerivAt f.eval (f.det / (f.den t)^2) t := by
  have ha := ((hasDerivAt_id' t).const_mul f.a).add_const f.b
  have hc := ((hasDerivAt_id' t).const_mul f.c).add_const f.d
  convert HasDerivAt.div ha hc ht using 1
  · rfl
  unfold det den
  ring

theorem sub_eval (ht : f.den t ≠ 0) (hy : f.den y ≠ 0) :
    f.eval y - f.eval t = (y-t) * f.det / (f.den y * f.den t) := by
  unfold eval
  rw [div_sub_div _ _ hy ht]
  congr 1
  unfold den det
  ring

/-- The extra factor D(y)/D(t) is crucial. The identity includes constant
maps and maps with derivative of either sign. -/
theorem tilted_displacement (h : ℝ → ℝ) (ht : 0 < f.den t) (hy : 0 < f.den y)
    (ht' : 0 ≤ h (f.eval t)) (hy' : 0 ≤ h (f.eval y)) :
    f.tilt t y * displacement h (f.eval t) (f.eval y) =
      (y-t)^2 * geom (f.response h t) (f.response h y) := by
  have hr₁ : 0 ≤ f.response h t := mul_nonneg (sq_nonneg _) ht'
  have hr₂ : 0 ≤ f.response h y := mul_nonneg (sq_nonneg _) hy'
  have hL : 0 ≤ f.tilt t y * displacement h (f.eval t) (f.eval y) :=
    mul_nonneg (div_nonneg hy.le ht.le) (mul_nonneg (sq_nonneg _) (geom_nonneg ht' hy'))
  have hR : 0 ≤ (y-t)^2 * geom (f.response h t) (f.response h y) :=
    mul_nonneg (sq_nonneg _) (geom_nonneg hr₁ hr₂)
  apply (pow_left_inj₀ hL hR (show (4:ℕ) ≠ 0 by decide)).mp
  unfold displacement tilt
  rw [mul_pow, mul_pow, mul_pow, geom_fourth ht' hy', geom_fourth hr₁ hr₂,
      f.sub_eval ht.ne' hy.ne']
  unfold response
  rw [(f.hasDerivAt ht.ne').deriv, (f.hasDerivAt hy.ne').deriv]
  field_simp

/-- Ordinary positive and negative signed inputs with sibling product v. -/
def plus (u w F v : ℝ) : Mobius := ⟨F*v, u, -(w*v), 1⟩
def minus (u v : ℝ) : Mobius := ⟨-(u*v), u, -(u*v), 1⟩

theorem plus_data (u w F v t : ℝ) :
    (plus u w F v).den t = 1-w*t*v ∧
    (plus u w F v).eval t = (u+F*t*v)/(1-w*t*v) := by
  unfold eval plus den
  constructor
  · ring
  · congr 1 <;> ring

theorem minus_data (u v t : ℝ) :
    (minus u v).den t = 1-u*t*v ∧
    (minus u v).eval t = u*(1-t*v)/(1-u*t*v) := by
  unfold eval minus den
  constructor
  · ring
  · congr 1 <;> ring
end Mobius


/-- Weighted arithmetic-geometric mean after normalizing the two responses. -/
theorem geom_le_scaled {x y a b : ℝ} (hx : 0 ≤ x) (hy : 0 ≤ y)
    (ha : 0 < a) (hb : 0 < b) :
    geom x y ≤ geom a b * (3/4*(x/a) + 1/4*(y/b)) := by
  have hn := Real.geom_mean_le_arith_mean2_weighted
    (by norm_num : (0:ℝ) ≤ 3/4) (by norm_num : (0:ℝ) ≤ 1/4)
    (div_nonneg hx ha.le) (div_nonneg hy hb.le) (by norm_num)
  refine le_trans (le_of_eq ?_)
    (mul_le_mul_of_nonneg_left hn (geom_nonneg ha.le hb.le))
  unfold geom
  rw [Real.div_rpow hx ha.le, Real.div_rpow hy hb.le]
  have h₁ := Real.rpow_pos_of_pos ha (3/4:ℝ)
  have h₂ := Real.rpow_pos_of_pos hb (1/4:ℝ)
  field_simp

variable {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω}

/-- Hölder in normalized form. The integral is proved to exist before
using it, avoiding any convention for a divergent integral. -/
theorem geom_integral {x y : Ω → ℝ} {a b q : ℝ} (ha : 0 < a) (hb : 0 < b)
    (hx : ∀ᵐ z ∂μ, 0 ≤ x z) (hy : ∀ᵐ z ∂μ, 0 ≤ y z)
    (ix : Integrable x μ) (iy : Integrable y μ)
    (bx : ∫ z, x z ∂μ ≤ q * a) (by' : ∫ z, y z ∂μ ≤ q * b) :
    Integrable (fun z => geom (x z) (y z)) μ ∧
    (∫ z, geom (x z) (y z) ∂μ) ≤ q * geom a b := by
  have i₁ := (ix.div_const a).const_mul (3/4:ℝ)
  have i₂ := (iy.div_const b).const_mul (1/4:ℝ)
  let H := fun z => geom a b * (3/4*(x z/a) + 1/4*(y z/b))
  have ih : Integrable H μ := (i₁.add i₂).const_mul (geom a b)
  have le : ∀ᵐ z ∂μ, geom (x z) (y z) ≤ H z := by
    filter_upwards [hx,hy] with z h₁ h₂ using geom_le_scaled h₁ h₂ ha hb
  have i : Integrable (fun z => geom (x z) (y z)) μ := by
    refine ih.mono' ?_ ?_
    · exact ((ix.aemeasurable.pow_const (3/4:ℝ)).mul
        (iy.aemeasurable.pow_const (1/4:ℝ))).aestronglyMeasurable
    · filter_upwards [hx,hy,le] with z h₁ h₂ hz
      rwa [Real.norm_of_nonneg (geom_nonneg h₁ h₂)]
  refine ⟨i, (integral_mono_ae i ih le).trans ?_⟩
  unfold H
  rw [integral_const_mul, integral_add i₁ i₂, integral_const_mul, integral_const_mul,
    integral_div, integral_div, mul_comm q]
  apply mul_le_mul_of_nonneg_left _ (geom_nonneg ha.le hb.le)
  linarith only [(div_le_iff₀ ha).mpr bx, (div_le_iff₀ hb).mpr by']


/-- The expected marked displacement contracts by the same factor q as
the squared derivative. The measure can already include the two signs,
the choice of the marked child and the Poisson intensity. -/
theorem tilted_contraction {f : Ω → Mobius} {h : ℝ → ℝ} {t y q : ℝ}
    (ht : 0 < h t) (hy : 0 < h y)
    (dt : ∀ᵐ z ∂μ, 0 < (f z).den t) (dy : ∀ᵐ z ∂μ, 0 < (f z).den y)
    (pt : ∀ᵐ z ∂μ, 0 ≤ h ((f z).eval t)) (py : ∀ᵐ z ∂μ, 0 ≤ h ((f z).eval y))
    (it : Integrable (fun z => (f z).response h t) μ)
    (iy : Integrable (fun z => (f z).response h y) μ)
    (bt : (∫ z, (f z).response h t ∂μ) ≤ q * h t)
    (by' : (∫ z, (f z).response h y ∂μ) ≤ q * h y) :
    Integrable (fun z => (f z).tilt t y *
      displacement h ((f z).eval t) ((f z).eval y)) μ ∧
    (∫ z, (f z).tilt t y * displacement h ((f z).eval t) ((f z).eval y) ∂μ)
      ≤ q * displacement h t y := by
  have ht' : ∀ᵐ z ∂μ, 0 ≤ (f z).response h t := by
    filter_upwards [pt] with z h₁ using mul_nonneg (sq_nonneg _) h₁
  have hy' : ∀ᵐ z ∂μ, 0 ≤ (f z).response h y := by
    filter_upwards [py] with z h₁ using mul_nonneg (sq_nonneg _) h₁
  obtain ⟨i,b⟩ := geom_integral ht hy ht' hy' it iy bt by'
  have he : (fun z => (f z).tilt t y * displacement h ((f z).eval t) ((f z).eval y))
      =ᵐ[μ] (fun z => (y-t)^2 * geom ((f z).response h t) ((f z).response h y)) := by
    filter_upwards [dt,dy,pt,py] with z h₁ h₂ h₃ h₄
    exact (f z).tilted_displacement h h₁ h₂ h₃ h₄
  refine ⟨(i.const_mul _).congr he.symm, ?_⟩
  rw [integral_congr_ae he, integral_const_mul]
  exact (mul_le_mul_of_nonneg_left b (sq_nonneg _)).trans_eq (by unfold displacement; ring)


/-- Conditional on the fixed prior t and a fixed background, the likelihood
tilt preserves the total mass and transports calibration to the new prior.
The report distribution need not be discrete or normalized. -/
theorem Mobius.tilt_calibration [IsFiniteMeasure μ] (f : Mobius) {t : ℝ} {Y : Ω → ℝ}
    (ht : 0 < f.den t) (hY : ∀ᵐ z ∂μ, 0 < f.den (Y z))
    (hi : Integrable Y μ) (hc : ∫ z, Y z ∂μ = t * μ.real Set.univ) :
    (∀ᵐ z ∂μ, 0 < f.tilt t (Y z)) ∧
    Integrable (fun z => f.tilt t (Y z)) μ ∧
    Integrable (fun z => f.tilt t (Y z) * f.eval (Y z)) μ ∧
    (∫ z, f.tilt t (Y z) ∂μ) = μ.real Set.univ ∧
    (∫ z, f.tilt t (Y z) * f.eval (Y z) ∂μ) = f.eval t * μ.real Set.univ := by
  have he : (fun z => f.tilt t (Y z) * f.eval (Y z))
      =ᵐ[μ] (fun z => (f.a * Y z + f.b) / f.den t) := by
    filter_upwards [hY] with z hz
    dsimp only [Mobius.tilt, Mobius.eval]
    field_simp
  have hlin (a b : ℝ) :
      (∫ z, (a * Y z + b) / f.den t ∂μ) = (a*t+b)/f.den t * μ.real Set.univ := by
    rw [integral_div, integral_add (hi.const_mul a) (integrable_const b),
      integral_const_mul, integral_const, hc, smul_eq_mul]
    ring
  refine ⟨?_, ((hi.const_mul f.c).add (integrable_const f.d)).div_const _,
    (((hi.const_mul f.a).add (integrable_const f.b)).div_const _).congr he.symm, ?_, ?_⟩
  · filter_upwards [hY] with z hz using div_pos hz ht
  · exact (hlin f.c f.d).trans (show f.den t / f.den t * μ.real Set.univ = _ by
      rw [div_self ht.ne', one_mul])
  · rw [integral_congr_ae he]
    exact hlin f.a f.b


namespace Mobius
variable {u w F t v : ℝ}

/-- The probability of survival on the positive branch is bounded below
by the product of the background and sibling survivals. -/
theorem plus_survival (hu : u ∈ Set.Ico (0:ℝ) 1) (hw : 0 ≤ w) (hF : 0 ≤ F)
    (hs : u + w + F = 1) (hv : v ∈ Set.Ico (0:ℝ) 1) (ht : t ∈ Set.Icc (0:ℝ) 1) :
    0 < (plus u w F v).den t ∧ (plus u w F v).eval t ∈ Set.Ico (0:ℝ) 1 ∧
    (1-u)*(1-v) ≤ 1 - (plus u w F v).eval t := by
  obtain ⟨hud, hue⟩ := hu
  obtain ⟨hvd, hve⟩ := hv
  obtain ⟨htd, hte⟩ := ht
  have hw' : w ≤ 1 := by linarith
  have tp := mul_le_of_le_one_left hvd hte
  have wp := mul_le_of_le_one_left (mul_nonneg htd hvd) hw'
  rw [← mul_assoc] at wp
  have hd : 0 < 1-w*t*v := sub_pos.mpr (lt_of_le_of_lt (wp.trans tp) hve)
  have hy : (1-u)*(1-v) ≤ 1 - (plus u w F v).eval t := by
    rw [(plus_data u w F v t).2]
    calc
      _ ≤ (1-u)*(1-t*v) := mul_le_mul_of_nonneg_left (sub_le_sub_left tp _) (sub_nonneg.mpr hue.le)
      _ ≤ (1-u)*(1-t*v) / (1-w*t*v) :=
        le_div_iff₀ hd |>.mpr
          (mul_le_of_le_one_right
            (mul_nonneg (sub_nonneg.mpr hue.le) (sub_nonneg.mpr (tp.trans hve.le)))
            (sub_le_self _ (by positivity)))
      _ = _ := by
        rw [div_eq_iff hd.ne', sub_mul _ _ (1-w*t*v), div_mul_cancel₀ _ hd.ne']
        linarith only [congrArg (fun r : ℝ => r*t*v) hs]
  refine ⟨(plus_data u w F v t).1.symm ▸ hd, ⟨?_, ?_⟩, hy⟩
  · rw [(plus_data u w F v t).2]
    exact div_nonneg (by positivity) hd.le
  · exact sub_pos.mp (lt_of_lt_of_le (mul_pos (sub_pos.mpr hue) (sub_pos.mpr hve)) hy)

/-- On the other branch survival can only grow. -/
theorem minus_survival (hu : u ∈ Set.Ico (0:ℝ) 1) (hv : v ∈ Set.Ico (0:ℝ) 1)
    (ht : t ∈ Set.Icc (0:ℝ) 1) :
    0 < (minus u v).den t ∧ (minus u v).eval t ∈ Set.Ico (0:ℝ) 1 ∧
    (minus u v).eval t ≤ u := by
  obtain ⟨hud, hue⟩ := hu
  obtain ⟨hvd, hve⟩ := hv
  obtain ⟨htd, hte⟩ := ht
  have tp := mul_le_of_le_one_left hvd hte
  have wp := mul_le_of_le_one_left (mul_nonneg htd hvd) hue.le
  rw [← mul_assoc] at wp
  have hd : 0 < 1-u*t*v := sub_pos.mpr (lt_of_le_of_lt (wp.trans tp) hve)
  rw [(minus_data u v t).1, (minus_data u v t).2]
  have hy : u*(1-t*v)/(1-u*t*v) ≤ u :=
    (div_le_iff₀ hd).mpr (mul_le_mul_of_nonneg_left (sub_le_sub_left wp _) hud)
  exact ⟨hd, ⟨div_nonneg (mul_nonneg hud (sub_nonneg.mpr (tp.trans hve.le))) hd.le,
    hy.trans_lt hue⟩, hy⟩
end Mobius


/-- The gap beyond the tangent to the (n+1)-st power at t. -/
def powerGap (n : ℕ) (t y : ℝ) :=
  y^(n+1) - t^(n+1) - (n+1:ℝ) * t^n * (y-t)

/-- The quadratic estimate including t=0 and y=1, by the exact polynomial
recursion. In the application the power is n+1 and the prior has weight t^l. -/
theorem powerGap_bound {t y : ℝ} (ht : t ∈ Set.Icc (0:ℝ) 1) (hy : y ∈ Set.Icc (0:ℝ) 1)
    (n : ℕ) : powerGap n t y ∈ Set.Icc 0 (↑((n+1).choose 2) * (y-t)^2) := by
  induction n with
  | zero => simp [powerGap]
  | succ n ih =>
    have he : powerGap (n+1) t y =
        y * powerGap n t y + (n+1:ℝ) * t^n * (y-t)^2 := by
      unfold powerGap
      simp only [pow_succ, Nat.cast_add, Nat.cast_one]
      ring
    rw [he, Nat.choose_succ_succ' (n+1) 1, Nat.choose_one_right, Nat.cast_add,
      Nat.cast_add, Nat.cast_one]
    constructor
    · exact add_nonneg (mul_nonneg hy.1 ih.1)
        (mul_nonneg (mul_nonneg (by positivity) (pow_nonneg ht.1 _)) (sq_nonneg _))
    · have h₁ := (mul_le_of_le_one_left ih.1 hy.2).trans ih.2
      have h₂ := mul_le_mul_of_nonneg_right
        (mul_le_of_le_one_right (by positivity : 0 ≤ (n+1:ℝ))
          (pow_le_one₀ (n := n) ht.1 ht.2)) (sq_nonneg (y-t))
      linarith only [h₁, h₂]

theorem powerGap_displacement {t y : ℝ} {h : ℝ → ℝ}
    (ht : t ∈ Set.Icc (0:ℝ) 1) (hy : y ∈ Set.Icc (0:ℝ) 1)
    (bt : 1 ≤ h t) (by' : 1 ≤ h y) (n l : ℕ) :
    t^l * powerGap n t y ∈ Set.Icc 0 (↑((n+1).choose 2) * displacement h t y) := by
  have hp := powerGap_bound ht hy n
  have hg : 1 ≤ geom (h t) (h y) :=
    one_le_mul_of_one_le_of_one_le (Real.one_le_rpow bt (by norm_num))
      (Real.one_le_rpow by' (by norm_num))
  exact ⟨mul_nonneg (pow_nonneg ht.1 _) hp.1,
    ((mul_le_of_le_one_left hp.1 (pow_le_one₀ ht.1 ht.2)).trans hp.2).trans
      (mul_le_mul_of_nonneg_left (le_mul_of_one_le_right (sq_nonneg _) hg)
        (Nat.cast_nonneg _))⟩


/-- For any finite calibrated marked measure, every mixed moment change
is nonnegative and controlled by the weighted displacement. Testing the
calibration only against powers of the prior suffices. -/
theorem calibrated_moment_bound [IsFiniteMeasure μ] {T Y : Ω → ℝ} {h : ℝ → ℝ}
    (mT : Measurable T) (mY : Measurable Y)
    (ht : ∀ᵐ z ∂μ, T z ∈ Set.Icc (0:ℝ) 1) (hy : ∀ᵐ z ∂μ, Y z ∈ Set.Icc (0:ℝ) 1)
    (bt : ∀ᵐ z ∂μ, 1 ≤ h (T z)) (by' : ∀ᵐ z ∂μ, 1 ≤ h (Y z))
    (hc : ∀ j : ℕ, ∫ z, (T z)^j * (Y z - T z) ∂μ = 0)
    (hi : Integrable (fun z => displacement h (T z) (Y z)) μ)
    (n l : ℕ) :
    (∫ z, (T z)^l * ((Y z)^(n+1) - (T z)^(n+1)) ∂μ) ∈
      Set.Icc 0 (↑((n+1).choose 2) * ∫ z, displacement h (T z) (Y z) ∂μ) := by
  let G := fun z => (T z)^l * powerGap n (T z) (Y z)
  have hg : ∀ᵐ z ∂μ, G z ∈ Set.Icc 0
      (↑((n+1).choose 2) * displacement h (T z) (Y z)) := by
    filter_upwards [ht,hy,bt,by'] with z h₁ h₂ h₃ h₄
    exact powerGap_displacement h₁ h₂ h₃ h₄ n l
  have ig : Integrable G μ := by
    refine (hi.const_mul ↑((n+1).choose 2)).mono' ?_ ?_
    · apply Measurable.aestronglyMeasurable
      unfold G powerGap
      fun_prop
    · filter_upwards [hg] with z hz
      rw [Real.norm_of_nonneg hz.1]
      exact hz.2
  have i₁ : Integrable (fun z => Y z - T z) μ := by
    refine (integrable_const (1:ℝ)).mono' (mY.sub mT).aestronglyMeasurable ?_
    filter_upwards [ht,hy] with z hz hw
    rw [Real.norm_eq_abs]
    exact abs_le.mpr ⟨by linarith only [hw.1, hz.2], by linarith only [hz.1, hw.2]⟩
  have i₂ : Integrable (fun z => T z^(l+n) * (Y z - T z)) μ := by
    refine i₁.bdd_mul (c := (1:ℝ)) (mT.pow_const _).aestronglyMeasurable ?_
    filter_upwards [ht] with z hz
    rw [Real.norm_of_nonneg (pow_nonneg hz.1 _)]
    exact pow_le_one₀ hz.1 hz.2
  have he : (fun z => (T z)^l * ((Y z)^(n+1) - (T z)^(n+1))) =
      fun z => G z + (n+1:ℝ) * (T z^(l+n) * (Y z - T z)) := by
    funext z
    unfold G powerGap
    rw [pow_add]
    ring
  rw [he, integral_add ig (i₂.const_mul _), integral_const_mul, hc, mul_zero, add_zero,
      ← integral_const_mul]
  exact ⟨integral_nonneg_of_ae (hg.mono fun _ hz => hz.1),
    integral_mono_ae ig (hi.const_mul _) (hg.mono fun _ hz => hz.2)⟩


theorem tilted_contraction_mem {f : Ω → Mobius} {h : ℝ → ℝ} {t y q : ℝ}
    (ht : 0 < h t) (hy : 0 < h y)
    (dt : ∀ᵐ z ∂μ, 0 < (f z).den t) (dy : ∀ᵐ z ∂μ, 0 < (f z).den y)
    (pt : ∀ᵐ z ∂μ, 0 ≤ h ((f z).eval t)) (py : ∀ᵐ z ∂μ, 0 ≤ h ((f z).eval y))
    (it : Integrable (fun z => (f z).response h t) μ)
    (iy : Integrable (fun z => (f z).response h y) μ)
    (bt : (∫ z, (f z).response h t ∂μ) ≤ q * h t)
    (by' : (∫ z, (f z).response h y ∂μ) ≤ q * h y) :
    (∫ z, (f z).tilt t y * displacement h ((f z).eval t) ((f z).eval y) ∂μ) ∈
      Set.Icc 0 (q * displacement h t y) := by
  refine ⟨integral_nonneg_of_ae ?_,
    (tilted_contraction ht hy dt dy pt py it iy bt by').2⟩
  filter_upwards [dt,dy,pt,py] with z d₁ d₂ h₁ h₂
  exact mul_nonneg (div_nonneg d₂.le d₁.le)
    (mul_nonneg (sq_nonneg _) (geom_nonneg h₁ h₂))

variable {β : Type*} [MeasurableSpace β] {ν : Measure β}

/-- Average the single-input bound over the input measure. The output
experiment retains the actual likelihood factor for each sign. -/
theorem tilted_average {T Y : Ω → ℝ} {f : Ω → β → Mobius} {h : ℝ → ℝ} {q : ℝ}
    (hi : Integrable (fun z => displacement h (T z) (Y z)) μ)
    (hm : AEStronglyMeasurable (fun z => ∫ b, (f z b).tilt (T z) (Y z) *
      displacement h ((f z b).eval (T z)) ((f z b).eval (Y z)) ∂ν) μ)
    (hstep : ∀ᵐ z ∂μ, (∫ b, (f z b).tilt (T z) (Y z) *
      displacement h ((f z b).eval (T z)) ((f z b).eval (Y z)) ∂ν) ∈
      Set.Icc 0 (q * displacement h (T z) (Y z))) :
    (∫ z, ∫ b, (f z b).tilt (T z) (Y z) *
      displacement h ((f z b).eval (T z)) ((f z b).eval (Y z)) ∂ν ∂μ)
      ≤ q * ∫ z, displacement h (T z) (Y z) ∂μ := by
  rw [← integral_const_mul]
  have ii := (hi.const_mul q).mono' hm (by
    filter_upwards [hstep] with z hz
    rw [Real.norm_of_nonneg hz.1]
    exact hz.2)
  exact integral_mono_ae ii (hi.const_mul q) (hstep.mono fun _ hz => hz.2)


/-- Unnormalized mass at a pair of input and background samples. -/
def markedCost (f : Ω → β → Mobius) (h : ℝ → ℝ) (T Y : Ω → ℝ)
    (z : Ω × β) : ℝ := (f z.1 z.2).tilt (T z.1) (Y z.1) *
      displacement h ((f z.1 z.2).eval (T z.1)) ((f z.1 z.2).eval (Y z.1))

/-- The expected marked displacement under the full joint law.
The product integrability required to change the order of integration
follows from the one-step derivative bounds. -/
theorem tilted_product [SFinite μ] [SFinite ν] {T Y : Ω → ℝ} {f : Ω → β → Mobius}
    {h : ℝ → ℝ} {q : ℝ}
    (hi : Integrable (fun z => displacement h (T z) (Y z)) μ)
    (hm : AEStronglyMeasurable (markedCost f h T Y) (μ.prod ν))
    (hstep : ∀ᵐ z ∂μ, 0 < h (T z) ∧ 0 < h (Y z) ∧
      (∀ᵐ b ∂ν, 0 < (f z b).den (T z)) ∧ (∀ᵐ b ∂ν, 0 < (f z b).den (Y z)) ∧
      (∀ᵐ b ∂ν, 0 ≤ h ((f z b).eval (T z))) ∧ (∀ᵐ b ∂ν, 0 ≤ h ((f z b).eval (Y z))) ∧
      Integrable (fun b => (f z b).response h (T z)) ν ∧
      Integrable (fun b => (f z b).response h (Y z)) ν ∧
      (∫ b, (f z b).response h (T z) ∂ν) ≤ q * h (T z) ∧
      (∫ b, (f z b).response h (Y z) ∂ν) ≤ q * h (Y z)) :
    Integrable (markedCost f h T Y) (μ.prod ν) ∧
    (∫ p, markedCost f h T Y p ∂(μ.prod ν))
      ≤ q * ∫ z, displacement h (T z) (Y z) ∂μ := by
  let G := markedCost f h T Y
  have hp : ∀ᵐ z ∂μ,
      Integrable (fun b => G (z,b)) ν ∧
      (∀ᵐ b ∂ν, 0 ≤ G (z,b)) ∧
      (∫ b, G (z,b) ∂ν) ≤ q * displacement h (T z) (Y z) := by
    filter_upwards [hstep] with z hz
    obtain ⟨ht,hy,dt,dy,pt,py,it,iy,bt,by'⟩ := hz
    obtain ⟨i,B⟩ := tilted_contraction ht hy dt dy pt py it iy bt by'
    refine ⟨i, ?_, B⟩
    filter_upwards [dt,dy,pt,py] with b d₁ d₂ h₁ h₂
    exact mul_nonneg (div_nonneg d₂.le d₁.le)
      (mul_nonneg (sq_nonneg _) (geom_nonneg h₁ h₂))
  have ip : Integrable G (μ.prod ν) := by
    refine (integrable_prod_iff hm).mpr
      ⟨hp.mono fun _ hz => hz.1, (hi.const_mul q).mono' hm.norm.integral_prod_right' ?_⟩
    filter_upwards [hp] with z hz
    change ‖∫ b, ‖G (z,b)‖ ∂ν‖ ≤ q * displacement h (T z) (Y z)
    rw [Real.norm_of_nonneg (integral_nonneg (fun b => norm_nonneg (G (z,b))))]
    refine le_trans (le_of_eq (integral_congr_ae ?_)) hz.2.2
    exact hz.2.1.mono fun _ h' => Real.norm_of_nonneg h'
  refine ⟨ip, ?_⟩
  rw [MeasureTheory.integral_prod _ ip, ← integral_const_mul]
  exact integral_mono_ae ip.integral_prod_left (hi.const_mul q) (hp.mono fun _ hz => hz.2.2)

end
end Stationarity

