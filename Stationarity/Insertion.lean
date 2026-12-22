module
public import Stationarity.Iteration
import all Stationarity.Iteration
@[expose] public section


/-!
Scalar two-insertion tests suffice to identify the operator from Proposition
B.4. The second test uses the square root of the weight alone. The extra
factor √a occurs only after transferring the raw output to the symmetric
operator R K R.
-/

open Set MeasureTheory
open scoped RealInnerProductSpace
noncomputable section
namespace Stationarity

/-- Identify two vectors by scalar tests on the two-point family. -/
theorem eq_of_twoPoint_tests (w : ℕ × ℕ → ℝ) (hw : ∀ i, w i ∈ Ioc (0:ℝ) 1)
    {x y : MomentSpace} (h : ∀ s ∈ twoPointFamily w hw, ⟪s,x⟫ = ⟪s,y⟫) :
    x = y := by
  apply (twoPointFamily_dense w hw).eq_of_inner_right
  rintro ⟨s,hs⟩
  change ⟪s,x⟫ = ⟪s,y⟫
  induction hs using Submodule.span_induction with
  | mem s hs => exact h s hs
  | zero => simp
  | add s t _ _ hs ht => rw [inner_add_left, inner_add_left, hs, ht]
  | smul α s _ hs => rw [real_inner_smul_left, real_inner_smul_left, hs]

def rawWeight (i : ℕ × ℕ) := Real.sqrt (momentWeight i)

theorem rawWeight_mem (i : ℕ × ℕ) : rawWeight i ∈ Ioc (0:ℝ) 1 := by
  simpa only [testWeight, rawWeight, mul_one] using
    (testWeight_mem (a := fun _ => 1) (fun _ => ⟨zero_lt_one, le_rfl⟩) i)

/-- The scalar identity to check is the mixed derivative evaluated first
on R²m and then on a second raw two-point vector. -/
theorem GramRepresentation.insert_of_scalar {C : Curve} {D : SpectralData C}
    {K : MomentSpace →L[ℝ] MomentSpace} {r : ℝ} (G : GramRepresentation D K r)
    {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω}
    {F : Ω → MomentSpace} (hi : Integrable F μ) (m : MomentSpace)
    (ht : ∀ s ∈ twoPointFamily rawWeight rawWeight_mem,
      (6*r * ∫ z, Real.exp (D.u z) * (G.U s z * G.U m z) ∂D.μ) =
      ∫ ω, ⟪s,F ω⟫ ∂μ) :
    K m = ∫ ω, F ω ∂μ := by
  apply eq_of_twoPoint_tests rawWeight rawWeight_mem
  intro s hs
  rw [G.pairing, ht s hs]
  exact (innerSL ℝ s).integral_comp_comm hi

/-- One step described by a raw vector with the √w weight, before applying R.
Its finite output integral and the physical mixed-derivative representation
are supplied separately. -/
structure ScalarInsertion {C : Curve} {D : SpectralData C}
    {K : MomentSpace →L[ℝ] MomentSpace} {r : ℝ} (G : GramRepresentation D K r)
    (R : MomentSpace →L[ℝ] MomentSpace) (q : ℝ) where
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
  raw : MarkPair → MomentSpace
  coords : ∀ z : MarkPair, z.Good → ∀ i, raw z i = rawWeight i * z.change i
  int : ∀ z : MarkPair, z.Good → Integrable (fun ω => raw (z.next (f ω))) μ
  mixed : ∀ z : MarkPair, z.Good → ∀ s ∈ twoPointFamily rawWeight rawWeight_mem,
    (6*r * ∫ x, Real.exp (D.u x) * (G.U s x * G.U (R (R (raw z))) x) ∂D.μ) =
    ∫ ω, ⟪s,raw (z.next (f ω))⟫ ∂μ

attribute [instance] ScalarInsertion.meas

def ScalarInsertion.step {C : Curve} {D : SpectralData C}
    {K R : MomentSpace →L[ℝ] MomentSpace} {r q : ℝ} {G : GramRepresentation D K r}
    (W : ScalarInsertion G R q) {a : ℕ × ℕ → ℝ}
    (hR : ∀ (x : MomentSpace) i, (R x) i = Real.sqrt (a i) * x i) :
    MarkedStep (R * K * R) a q where
  Ω := W.Ω
  μ := W.μ
  f := W.f
  h := W.h
  hh := W.hh
  valid := W.valid
  respInt := W.respInt
  resp := W.resp
  J z := R (W.raw z)
  coords z hz i := by
    rw [hR, W.coords z hz i, testWeight, Real.sqrt_mul (momentWeight_pos i).le, rawWeight]
    ring
  int z hz := R.integrable_comp (W.int z hz)
  insert z hz := by
    change R (K (R (R (W.raw z)))) = _
    rw [G.insert_of_scalar (W.int z hz) _ (W.mixed z hz)]
    exact (R.integral_comp_comm (W.int z hz)).symm

/-- The nonnumerical operator comparison from scalar mixed insertions,
with no hypothesis on the norm of the compressed update or its iterates. -/
theorem silent_strict_of_scalar_insertion {a c : ℕ × ℕ → ℝ} {r Δ δ q : ℝ}
    (P : Comparison 2 r momentWeight a c a Δ) (hf : FinalSlope P)
    (D : SpectralData P.site) (hr : 0 < r)
    (ha : ∀ i, a i ∈ Ioc (0 : ℝ) 1) (b : ℕ → ℝ) (hb : Summable b)
    (henv : ∀ i : ℕ × ℕ, a i ≤ b i.1)
    (hδ : 0 < δ) (hcap : ∀ i, (c i-a i)^2 < 4*δ*c i)
    (K R : MomentSpace →L[ℝ] MomentSpace)
    (G : GramRepresentation D K r)
    (hR : ∀ (x : MomentSpace) i, (R x) i = Real.sqrt (a i) * x i)
    (hq : 0 < q) (hbudget : q + δ * (3*r) ≤ 1)
    (W : ScalarInsertion G R q)
    (x : MomentSpace) (hx : ∀ i, x i = Real.sqrt (momentWeight i) * (c i^2-a i^2))
    (hV : ∀ᵐ z ∂D.μ, D.v z - D.u z = 3*r * G.U x z)
    (hne : c ≠ a) : Δ < 0 :=
  silent_strict_of_marked_step P hf D hr ha b hb henv hδ hcap K R G hR hq
    hbudget (W.step hR) x hx hV hne

end Stationarity
