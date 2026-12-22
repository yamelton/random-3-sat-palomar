module
public import Stationarity.Spectral
import all Stationarity.Spectral
public import Stationarity.Gram
import all Stationarity.Gram
@[expose] public section


/-!
The stationary comparison for three literals (Proposition B.4).
The first insertion at the final point is needed as well as that at the
initial point. All bounds below use symbolic positive parameters.
-/
open Set
open scoped RealInnerProductSpace
noncomputable section
namespace Stationarity
variable {ι : Type*} {r : ℝ} {w a c : ι → ℝ} {Δ δ : ℝ}

/-- The fixed-point equations at both ends give the endpoint derivatives. -/
def FinalSlope (P : Comparison 2 r w a c a Δ) :=
  HasSum (fun i => r*3*(w i*c i*(c i^2-a i^2))) (P.site.slope 1)

/-- The cancellation yielding 4λ times the weighted square.
The output total is the exact sum, rather than a truncated estimate. -/
theorem penalty_series (P : Comparison 2 r w a c a Δ) (hf : FinalSlope P) :
    HasSum (fun i => 6*r*w i*c i*(c i-a i)^2)
      (6*(P.site.remainder-Δ) - 2*(P.site.slope 1-P.site.slope 0)) := by
  unfold FinalSlope at hf
  apply ((P.anchored.mul_left 6).sub ((hf.sub P.initial).mul_left 2)).congr_fun
  intro i
  rw [gap_two]
  norm_num
  ring

/-- The factor 6 is a consequence of convexity of the second derivative. -/
theorem stationary_bound (P : Comparison 2 r w a c a Δ) (hf : FinalSlope P)
    (D : SpectralData P.site) :
    6 * Δ ≤ P.site.V 0 - ∑' i, 6*r*w i*c i*(c i-a i)^2 := by
  rw [(penalty_series P hf).tsum_eq]
  linarith only [D.remainder_bound]

/-- Comparison after using the two operator estimates. -/
theorem diagonal_strict {x y u : ℝ} (hr : 0 < r) (hu : 0 < u)
    (hx : 0 ≤ x) (hδ : 0 < δ)
    (hcap : (y-x)^2 < 4*δ*y) (hne : y ≠ x) :
    (3*r/2) * (u * (y^2-x^2)^2/(x+δ)) < 6*r*u*y*(y-x)^2 := by
  rw [← mul_div_assoc, div_lt_iff₀ (by positivity : 0 < x + δ)]
  have he := mul_pos (show 0 < (3*r/2)*u*(y-x)^2 by
    exact mul_pos (by positivity) (sq_pos_of_ne_zero (sub_ne_zero.mpr hne)))
    (sub_pos.mpr hcap)
  linarith only [he]

/-- If the logarithmic estimate supplies the coordinate cap, any
nontrivial stationary law in the small-information range loses strictly. -/
theorem silent_strict (P : Comparison 2 r w a c a Δ) (hf : FinalSlope P)
    (D : SpectralData P.site) (hr : 0 < r) (hw : ∀ i, 0 < w i)
    (ha : ∀ i, 0 ≤ a i) (hδ : 0 < δ)
    (hcap : ∀ i, (c i-a i)^2 < 4*δ*c i)
    {B : ℝ} (hdiag : HasSum (fun i => w i * (c i^2-a i^2)^2/(a i+δ)) B)
    (hV : P.site.V 0 ≤ (3*r/2) * B)
    (hne : c ≠ a) : Δ < 0 := by
  have hp := penalty_series P hf
  have hb := hdiag.mul_left (3*r/2)
  have he (i : ι) : (3*r/2) * (w i * (c i^2-a i^2)^2/(a i+δ)) ≤
      6*r*w i*c i*(c i-a i)^2 := by
    by_cases h : c i = a i
    · simp [h]
    exact (diagonal_strict hr (hw i) (ha i) hδ (hcap i) h).le
  obtain ⟨i,hi⟩ := Function.ne_iff.mp hne
  have hlt := Summable.tsum_lt_tsum (i := i) he
    (diagonal_strict hr (hw i) (ha i) hδ (hcap i) hi) hb.summable hp.summable
  rw [hb.tsum_eq] at hlt
  linarith only [stationary_bound P hf D, hV, hlt]

/-- The preceding strict score conclusion starting from decay on a
total family of marked test vectors. The three identifications on x and
v describe D = c²-a², its image under the diagonal inverse and the
second variation in the chosen Hilbert representation. -/
theorem silent_strict_of_total_decay
    (P : Comparison 2 r w a c a Δ) (hf : FinalSlope P)
    (D : SpectralData P.site) (hr : 0 < r) (hw : ∀ i, 0 < w i) (ha : ∀ i, 0 ≤ a i)
    (hδ : 0 < δ) (hcap : ∀ i, (c i-a i)^2 < 4*δ*c i)
    {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    (K R : E →L[ℝ] E)
    (hK : K.toLinearMap.IsSymmetric) (hR : R.toLinearMap.IsSymmetric)
    (hpos : ∀ x, 0 ≤ ⟪x,K x⟫) {q : ℝ} (hq : 0 < q) (hbudget : q + δ * (3*r) ≤ 1)
    (hbound : ∀ y, ⟪y,K y⟫ ≤ (3*r) * ‖y‖ ^ 2)
    (S : Set E) (hdense : Dense (Submodule.span ℝ S : Set E))
    (hdecay : ∀ y ∈ S, ∃ C : ℝ, ∀ n : ℕ,
      ⟪y,((R * K * R).toLinearMap ^ (2*n)) y⟫ ≤ C * q ^ (2*n))
    (x v : E) (hv : R (R v) + δ • v = x)
    (hdiag : HasSum (fun i => w i * (c i^2-a i^2)^2/(a i+δ)) ⟪x,v⟫)
    (hV : P.site.V 0 = (3*r/2) * ⟪x,K x⟫)
    (hne : c ≠ a) : Δ < 0 := by
  apply silent_strict P hf D hr hw ha hδ hcap hdiag _ hne
  rw [hV]
  exact mul_le_mul_of_nonneg_left
    (inverse_bound_of_total_decay K R hK hR hpos (by positivity) hq hδ.le
      hbudget hbound S hdense hdecay x v hv) (by positivity)
end Stationarity

