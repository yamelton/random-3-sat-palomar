module
public import Unified.InversionProofPoleIntegral
import all Unified.InversionProofPoleIntegral
@[expose] public section


/-! Division by t² occurs only after compensating the integrand.
The point t = 0 has zero mass under the original convolution law. -/
noncomputable section
namespace Stationarity.PoissonMix.Inversion
open MeasureTheory Filter Set Complex
open scoped FourierTransform ComplexConjugate Topology RealInnerProductSpace Real


def poleWeight (s : ℝ) := 1/s^2
def singular := weighted 1 (freq 1) poleWeight
instance : SFinite singular := by unfold singular; infer_instance

variable {a b : ℝ} (ha : 0 < a) (hb : 0 < b)
include ha hb

theorem pole_piece (s : ℝ) :
    ↑(poleWeight s) * upper a b (1,s) = ↑(-(a*b)) * twice (gap a b) s := by
  have eq : upper a b (1,s) = ↑(a*b)*(phase (gap a b) s - 1 - ↑(gap a b) * ↑s * I) := by
    change atom (exponentA 1 s) a b - residue s a b = _
    rw [post_phase ha hb,show 1+1 = (2:ℕ) by rfl,mid_sq ha hb]
    unfold gap residue E
    push_cast
    ring
  rw [eq,twice,poleWeight,Complex.ofReal_div,Complex.ofReal_one,Complex.ofReal_pow,
    Complex.ofReal_neg,mul_pow,Complex.I_sq,mul_neg_one,div_neg]
  ring

theorem pole_sum : Integrable (upper a b) singular ∧
    (∫ i, upper a b i ∂singular) = ↑(-(a*b)*shape (gap a b)) := by
  obtain ⟨hi,he⟩ := twice_sum (gap a b)
  refine weighted_integral (w:=poleWeight) (by unfold poleWeight; fun_prop)
    (fun s => by unfold poleWeight; positivity) (upper_m a b) (Eventually.of_forall (pole_piece ha hb))
    (hi.const_mul ↑(-(a*b))) ?_
  rw [integral_const_mul,he,Complex.ofReal_mul]

theorem shape_gap :
    shape (gap a b) = Real.log (a+b) - (Real.log a + Real.log b)/2 - Real.log 2 := by
  rw [shape,soft_gap ha hb,gap]
  ring

end Stationarity.PoissonMix.Inversion
