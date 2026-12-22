module
public import Mathlib.Tactic.LinearCombination
public import Stationarity.GramTest
import all Stationarity.GramTest
public import Stationarity.Tilt
import all Stationarity.Tilt
public import Mathlib.MeasureTheory.Integral.Bochner.ContinuousLinearMap
public import Mathlib.Data.Nat.Choose.Cast
@[expose] public section


/-!
Iteration on two-point reports. For each fixed background the fractional
linear update takes a calibrated two-point report to a calibrated two-point
report, allowing the two outputs to coincide. This lets us induct with one
step at a time. We never need to assert regularity of an entire tree of
weighted iterates.
-/

open Set MeasureTheory
noncomputable section
namespace Stationarity

/-- Two atoms u and v, with masses p and s, on a prior t. -/
structure MarkPair where
  t : ℝ
  u : ℝ
  v : ℝ
  p : ℝ
  s : ℝ

namespace MarkPair

structure Good (z : MarkPair) : Prop where
  ht : z.t ∈ Ico (0 : ℝ) 1
  hu : z.u ∈ Ico (0 : ℝ) 1
  hv : z.v ∈ Ico (0 : ℝ) 1
  hp : 0 ≤ z.p
  hs : 0 ≤ z.s
  mean : z.p * (z.u - z.t) + z.s * (z.v - z.t) = 0

def next (z : MarkPair) (f : Mobius) : MarkPair :=
  ⟨f.eval z.t, f.eval z.u, f.eval z.v, z.p * f.tilt z.t z.u, z.s * f.tilt z.t z.v⟩

def cost (z : MarkPair) (h : ℝ → ℝ) :=
  z.p * displacement h z.t z.u + z.s * displacement h z.t z.v

def change (z : MarkPair) (i : ℕ × ℕ) :=
  z.t ^ i.2 * (z.p * (z.u^(i.1+2)-z.t^(i.1+2)) + z.s * (z.v^(i.1+2)-z.t^(i.1+2)))

/-- Calibration is preserved without any assumption that f increases. -/
theorem next_good {z : MarkPair} (hz : z.Good) {f : Mobius}
    (ht : 0 < f.den z.t ∧ f.eval z.t ∈ Ico (0:ℝ) 1)
    (hu : 0 < f.den z.u ∧ f.eval z.u ∈ Ico (0:ℝ) 1)
    (hv : 0 < f.den z.v ∧ f.eval z.v ∈ Ico (0:ℝ) 1) :
    (z.next f).Good := by
  refine ⟨ht.2, hu.2, hv.2, mul_nonneg hz.hp (div_nonneg hu.1.le ht.1.le),
    mul_nonneg hz.hs (div_nonneg hv.1.le ht.1.le), ?_⟩
  have he (y : ℝ) (hy : 0 < f.den y) :
      f.tilt z.t y * (f.eval y - f.eval z.t) = (y-z.t) * (f.det / (f.den z.t)^2) := by
    rw [Mobius.tilt, f.sub_eval ht.1.ne' hy.ne']
    field_simp [hy.ne',ht.1.ne']
  simp only [next, mul_assoc, he z.u hu.1, he z.v hv.1]
  rw [← mul_assoc, ← mul_assoc, ← add_mul, hz.mean, zero_mul]

theorem cost_nonneg {z : MarkPair} (hz : z.Good) {h : ℝ → ℝ}
    (hh : ∀ t ∈ Ico (0:ℝ) 1, 1 ≤ h t) : 0 ≤ z.cost h := by
  have h₀ (y : ℝ) (hy : y ∈ Ico (0:ℝ) 1) : 0 ≤ displacement h z.t y :=
    mul_nonneg (sq_nonneg _)
      (geom_nonneg (zero_le_one.trans (hh _ hz.ht)) (zero_le_one.trans (hh _ hy)))
  exact add_nonneg (mul_nonneg hz.hp (h₀ _ hz.hu)) (mul_nonneg hz.hs (h₀ _ hz.hv))

theorem change_bound {z : MarkPair} (hz : z.Good) {h : ℝ → ℝ}
    (hh : ∀ t ∈ Ico (0:ℝ) 1, 1 ≤ h t) (i : ℕ × ℕ) :
    |z.change i| ≤ z.cost h * (((i.1 : ℝ)+2) * ((i.1 : ℝ)+1)) := by
  have he : z.change i =
      z.p * (z.t^i.2 * powerGap (i.1+1) z.t z.u) +
      z.s * (z.t^i.2 * powerGap (i.1+1) z.t z.v) := by
    unfold change powerGap
    linear_combination
      z.t^i.2 * ((↑(i.1+1) : ℝ) + 1) * z.t^(i.1+1) * hz.mean
  have hg (y : ℝ) (hy : y ∈ Ico (0:ℝ) 1) :=
    powerGap_displacement (t := z.t) (y := y) ⟨hz.ht.1,hz.ht.2.le⟩
      ⟨hy.1,hy.2.le⟩ (hh _ hz.ht) (hh _ hy) (i.1+1) i.2
  have hu := hg _ hz.hu
  have hv := hg _ hz.hv
  have h₀ := cost_nonneg hz hh
  rw [he, abs_of_nonneg (add_nonneg (mul_nonneg hz.hp hu.1) (mul_nonneg hz.hs hv.1))]
  apply (add_le_add (mul_le_mul_of_nonneg_left hu.2 hz.hp)
    (mul_le_mul_of_nonneg_left hv.2 hz.hs)).trans
  rw [Nat.cast_choose_two, Nat.cast_add, Nat.cast_add, Nat.cast_one]
  have h₁ : 0 ≤ z.cost h * (((i.1 : ℝ)+2) * ((i.1 : ℝ)+1)) := by positivity
  unfold cost at h₁ ⊢
  linarith only [h₁]

end MarkPair

/-- One background step. The intensity in μ includes both signs and the
two choices of marked input. Only the averaged insertion at a single
two-point input is required. The response is a bound on the derivative
at one scalar, not a bound on the difference of two reports. -/
structure MarkedStep (T : MomentSpace →L[ℝ] MomentSpace)
    (a : ℕ × ℕ → ℝ) (q : ℝ) where
  Ω : Type
  [meas : MeasurableSpace Ω]
  μ : Measure Ω
  f : Ω → Mobius
  h : ℝ → ℝ
  hh : ∀ t ∈ Ico (0:ℝ) 1, 1 ≤ h t
  valid : ∀ t ∈ Ico (0:ℝ) 1, ∀ᵐ ω ∂μ,
    0 < (f ω).den t ∧ (f ω).eval t ∈ Ico (0:ℝ) 1
  respInt : ∀ t ∈ Ico (0:ℝ) 1, Integrable (fun ω => (f ω).response h t) μ
  resp : ∀ t ∈ Ico (0:ℝ) 1, (∫ ω, (f ω).response h t ∂μ) ≤ q * h t
  J : MarkPair → MomentSpace
  coords : ∀ z : MarkPair, z.Good → ∀ i, J z i = testWeight a i * z.change i
  int : ∀ z : MarkPair, z.Good → Integrable (fun ω => J (z.next (f ω))) μ
  insert : ∀ z : MarkPair, z.Good → T (J z) = ∫ ω, J (z.next (f ω)) ∂μ

attribute [instance] MarkedStep.meas

namespace MarkedStep

variable {T : MomentSpace →L[ℝ] MomentSpace} {a : ℕ × ℕ → ℝ} {q : ℝ}
  (W : MarkedStep T a q)

theorem next_valid {z : MarkPair} (hz : z.Good) :
    ∀ᵐ ω ∂W.μ, (z.next (W.f ω)).Good := by
  filter_upwards [W.valid _ hz.ht,W.valid _ hz.hu,W.valid _ hz.hv] with ω ht hu hv
  exact MarkPair.next_good hz ht hu hv

theorem contract {z : MarkPair} (hz : z.Good) :
    Integrable (fun ω => (z.next (W.f ω)).cost W.h) W.μ ∧
    (∫ ω, (z.next (W.f ω)).cost W.h ∂W.μ) ≤ q * z.cost W.h := by
  have hh (t : ℝ) (ht : t ∈ Ico (0:ℝ) 1) : 0 < W.h t :=
    zero_lt_one.trans_le (W.hh _ ht)
  have he (t : ℝ) (ht : t ∈ Ico (0:ℝ) 1) :
      ∀ᵐ ω ∂W.μ, 0 ≤ W.h ((W.f ω).eval t) :=
    (W.valid _ ht).mono (fun ω hω => (hh _ hω.2).le)
  have hp (y : ℝ) (hy : y ∈ Ico (0:ℝ) 1) :=
    tilted_contraction (f := W.f) (h := W.h) (hh _ hz.ht) (hh y hy)
      ((W.valid _ hz.ht).mono fun _ h => h.1) ((W.valid _ hy).mono fun _ h => h.1)
      (he _ hz.ht) (he _ hy) (W.respInt _ hz.ht) (W.respInt _ hy)
      (W.resp _ hz.ht) (W.resp _ hy)
  obtain ⟨iu,hu⟩ := hp _ hz.hu
  obtain ⟨iv,hv⟩ := hp _ hz.hv
  simp only [MarkPair.cost,MarkPair.next,mul_assoc]
  refine ⟨(iu.const_mul z.p).add (iv.const_mul z.s), ?_⟩
  rw [integral_add (iu.const_mul z.p) (iv.const_mul z.s),
    integral_const_mul, integral_const_mul]
  exact (add_le_add (mul_le_mul_of_nonneg_left hu hz.hp)
    (mul_le_mul_of_nonneg_left hv hz.hs)).trans_eq (by ring)

/-- A scalar estimate on one linear functional propagates under the
operator at the same rate as the tilted displacement. -/
theorem iterate_test (hq : 0 < q) (L : MomentSpace →L[ℝ] ℝ)
    {B : ℝ} (hB : 0 ≤ B)
    (hL : ∀ z : MarkPair, z.Good → |L (W.J z)| ≤ B * z.cost W.h)
    (j : ℕ) (z : MarkPair) (hz : z.Good) :
    |L ((T ^ j) (W.J z))| ≤ B * q ^ j * z.cost W.h := by
  induction j generalizing z with
  | zero => simpa using hL z hz
  | succ j ih =>
    let F := L.comp (T ^ j)
    let X (ω : W.Ω) := W.J (z.next (W.f ω))
    have hi : Integrable X W.μ := W.int z hz
    obtain ⟨hc,hm⟩ := W.contract hz
    have h₀ : 0 ≤ B * q ^ j := mul_nonneg hB (pow_nonneg hq.le j)
    rw [pow_succ T, ContinuousLinearMap.mul_apply, W.insert z hz]
    change |F (∫ ω, X ω ∂W.μ)| ≤ _
    rw [← F.integral_comp_comm hi]
    apply abs_integral_le_integral_abs.trans
    have he : ∀ᵐ ω ∂W.μ, |F (X ω)| ≤ B * q ^ j * (z.next (W.f ω)).cost W.h :=
      (W.next_valid hz).mono (fun ω hω => ih _ hω)
    apply (integral_mono_ae (F.integrable_comp hi).abs (hc.const_mul (B * q^j)) he).trans
    rw [integral_const_mul]
    exact (mul_le_mul_of_nonneg_left hm h₀).trans_eq (by ring)

private def coordL (i : ℕ × ℕ) : MomentSpace →L[ℝ] ℝ :=
  let L : MomentSpace →ₗ[ℝ] ℝ :=
    { toFun := fun x => x i
      map_add' := by intro x y; rfl
      map_smul' := by intro x y; rfl }
  L.mkContinuous 1 (by
    intro x
    rw [one_mul]
    exact lp.norm_apply_le_norm (by simp : (2 : ENNReal) ≠ 0) x i)

include W in
/-- The one-step mixed-insertion equality and the scalar tree derivative
bound suffice for all iterates on the total family. -/
theorem testDecay (hq : 0 < q) (ha : ∀ i, a i ∈ Ioc (0 : ℝ) 1) :
    TestDecay T q ha := by
  rintro y ⟨t,u,v,hu,hut,htv,hv,rfl⟩
  let z : MarkPair := ⟨t,u,v,v-t,t-u⟩
  have ht := hu.trans hut
  have htv' := htv.trans hv
  have hz : z.Good :=
    ⟨⟨ht.le,htv'⟩,⟨hu.le,hut.trans htv'⟩,⟨(ht.trans htv).le,hv⟩,
      (sub_pos.mpr htv).le,(sub_pos.mpr hut).le,by dsimp [z]; ring⟩
  have hy : twoPointVector _ (testWeight_mem ha) hu hut htv hv = W.J z := by
    apply lp.ext
    funext i
    rw [twoPoint_coordinate, W.coords _ hz i]
    unfold MarkPair.change
    dsimp [z]
    ring
  rw [hy]
  refine ⟨z.cost W.h, MarkPair.cost_nonneg hz W.hh, ?_⟩
  intro j i
  let B := testWeight a i * (((i.1 : ℝ)+2) * ((i.1 : ℝ)+1))
  have hw := (testWeight_mem ha i).1.le
  have hB : 0 ≤ B := by unfold B; positivity
  have hL (s : MarkPair) (hs : s.Good) :
      |coordL i (W.J s)| ≤ B * s.cost W.h := by
    change |W.J s i| ≤ _
    rw [W.coords _ hs i, abs_mul, abs_of_nonneg hw]
    apply (mul_le_mul_of_nonneg_left (MarkPair.change_bound hs W.hh i) hw).trans_eq
    unfold B
    ring
  have h := W.iterate_test hq (coordL i) hB hL j z hz
  change |((T ^ j) (W.J z)) i| ≤ _ at h
  have ep : T.toLinearMap ^ j = (T ^ j).toLinearMap := by
    clear h
    induction j with
    | zero => rfl
    | succ j ih => rw [pow_succ,pow_succ,ih]; rfl
  rw [ep]
  apply h.trans_eq
  unfold B
  ring

end MarkedStep
open scoped RealInnerProductSpace

/-- K is the silent Hessian divided by λ. In these coordinates the
bilinear coefficient is 4λ = 6r. The transform acts on ordinary ℓ²
after dividing out the square root of the weight. -/
structure GramRepresentation {C : Curve} (D : SpectralData C)
    (K : MomentSpace →L[ℝ] MomentSpace) (r : ℝ) where
  U : MomentSpace → D.Ω → ℝ
  square : ∀ x, Integrable (fun z => (U x z)^2) D.μ
  iso : ∀ x, 2 * (∫ z, (U x z)^2 ∂D.μ) = ‖x‖^2
  pairing : ∀ x y, ⟪x,K y⟫ =
    6*r * ∫ z, Real.exp (D.u z) * (U x z * U y z) ∂D.μ

namespace GramRepresentation

variable {C : Curve} {D : SpectralData C}
  {K : MomentSpace →L[ℝ] MomentSpace} {r : ℝ}
  (G : GramRepresentation D K r)

include G in
theorem symmetric : K.toLinearMap.IsSymmetric := by
  intro x y
  change ⟪K x,y⟫ = ⟪x,K y⟫
  rw [real_inner_comm, G.pairing, G.pairing]
  simp_rw [mul_comm (G.U y _) (G.U x _)]

include G in
theorem positive (hr : 0 < r) (x : MomentSpace) : 0 ≤ ⟪x,K x⟫ := by
  rw [G.pairing]
  exact mul_nonneg (by positivity)
    (integral_nonneg (fun z => mul_nonneg (Real.exp_nonneg _) (mul_self_nonneg _)))

include G in
theorem upper (hr : 0 < r) (x : MomentSpace) : ⟪x,K x⟫ ≤ (3*r) * ‖x‖^2 := by
  rw [G.pairing]
  calc
    _ ≤ 6*r * ∫ z, (G.U x z)^2 ∂D.μ := by
      apply mul_le_mul_of_nonneg_left _ (by positivity)
      apply integral_mono_of_nonneg
        (Filter.Eventually.of_forall (fun _ =>
          mul_nonneg (Real.exp_nonneg _) (mul_self_nonneg _))) (G.square x)
      filter_upwards [D.hu0] with z hz
      rw [sq]
      exact mul_le_of_le_one_left (mul_self_nonneg _) (Real.exp_le_one_iff.mpr hz)
    _ = _ := by rw [← G.iso]; ring

theorem at_zero (x : MomentSpace)
    (hx : ∀ᵐ z ∂D.μ, D.v z - D.u z = 3*r * G.U x z) :
    C.V 0 = (3*r/2) * ⟪x,K x⟫ := by
  rw [D.rep 0 ⟨le_rfl,zero_le_one⟩, expPath, G.pairing, ← mul_assoc, ← integral_const_mul]
  apply integral_congr_ae
  filter_upwards [hx] with z hz
  simp only [expKernel, sub_zero, one_mul, zero_mul, add_zero, hz]
  ring

end GramRepresentation

/-- Proposition B.4, operator part, from a single marked-pair insertion
and the spectral pairing. No multiple-step estimate is an input. -/
theorem silent_strict_of_marked_step {a c : ℕ × ℕ → ℝ} {r Δ δ q : ℝ}
    (P : Comparison 2 r momentWeight a c a Δ) (hf : FinalSlope P)
    (D : SpectralData P.site) (hr : 0 < r)
    (ha : ∀ i, a i ∈ Ioc (0 : ℝ) 1) (b : ℕ → ℝ) (hb : Summable b)
    (henv : ∀ i : ℕ × ℕ, a i ≤ b i.1)
    (hδ : 0 < δ) (hcap : ∀ i, (c i-a i)^2 < 4*δ*c i)
    (K R : MomentSpace →L[ℝ] MomentSpace)
    (G : GramRepresentation D K r)
    (hR : ∀ (x : MomentSpace) i, (R x) i = Real.sqrt (a i) * x i)
    (hq : 0 < q) (hbudget : q + δ * (3*r) ≤ 1)
    (W : MarkedStep (R * K * R) a q)
    (x : MomentSpace) (hx : ∀ i, x i = Real.sqrt (momentWeight i) * (c i^2-a i^2))
    (hV : ∀ᵐ z ∂D.μ, D.v z - D.u z = 3*r * G.U x z)
    (hne : c ≠ a) : Δ < 0 :=
  silent_strict_of_test_decay P hf D hr ha b hb henv hδ hcap K R G.symmetric hR
    (G.positive hr) hq hbudget (G.upper hr) (W.testDecay hq ha) x hx (G.at_zero x hV) hne

end Stationarity
