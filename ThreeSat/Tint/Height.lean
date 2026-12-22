module
public import ThreeSat.Tint.Bounds
import all ThreeSat.Tint.Bounds
@[expose] public section


/-! A rational support line at an arbitrary point t for the pair
of real powers with exponents one half and two thirds. -/
open Set Filter Finset Real Metric
open scoped Classical Topology
noncomputable section

namespace ThreeSat.Tint

open ThreeSat.Stencil ThreeSat.Enclosure ThreeSat.Packet ThreeSat.Linear
open scoped ComplexConjugate
set_option exponentiation.threshold 1024

open MeasureTheory ThreeSat.Info ThreeSat.Tree ThreeSat.Mellin ThreeSat.Thin ThreeSat.Coordinate
open scoped NNReal

open ThreeSat.Radar ThreeSat.Analytic ThreeSat.Spectrum ThreeSat.Weights

open ThreeSat.Stability ThreeSat.Hardy ThreeSat.Reference ThreeSat.Quadrature ThreeSat.Mesh

open ThreeSat.Blind


def hiA (t : ℝ) := (t^2+t+1)^2
def hiB (t : ℝ) := t^4*(2*t+1)
def hiD (t : ℝ) := 2*t*(t+1)^2*(t^2+2)

theorem support {z t : ℝ} (hz : z ∈ Icc (0:ℝ) 1) (ht : 0 ≤ t) :
    hiD t*(z^3-z^6) ≤ hiA t*(3*(z^4-z^6)) + hiB t*(1-z^6) := by
  apply sub_nonneg.mp
  rw [show hiA t*(3*(z^4-z^6)) + hiB t*(1-z^6) - hiD t*(z^3-z^6) =
    (z-t)^2*(1-z)*(2*t^3*z^2 + 2*t^3*z + 2*t^3 + t^2*z^3 + 5*t^2*z^2 +
      5*t^2*z + t^2 + 2*t*z^3 + 8*t*z^2 + 2*t*z + 3*z^3 + 3*z^2)
      by unfold hiA hiB hiD; ring]
  have hu := hz.1
  have hw := sub_nonneg.mpr hz.2
  positivity

theorem scalar {v t : ℝ} (hv : v ∈ Icc (0:ℝ) 1) (ht : 0 ≤ t) :
    hiD t*(√v-v) ≤ hiA t*benefit v + hiB t*(1-v) := by
  let z := v^((1:ℝ)/6)
  have h₃ : z^3 = √v := by
    rw [sqrt_eq_rpow,show z=v^((1:ℝ)/6) from rfl,← Real.rpow_mul_natCast hv.1]
    norm_num
  have h₄ : z^4 = v^Coordinate.ζ := by
    rw [Coordinate.ζ,show z=v^((1:ℝ)/6) from rfl,← Real.rpow_mul_natCast hv.1]; norm_num
  have h₆ : z^6 = v := by
    rw [show z=v^((1:ℝ)/6) from rfl,← Real.rpow_mul_natCast hv.1]; norm_num
  have he := support (z:=z)
    ⟨rpow_nonneg hv.1 _,rpow_le_one hv.1 hv.2 (by norm_num)⟩ ht
  rw [h₃,h₄,h₆] at he
  exact he

theorem height {E : Experiment} (h : E.Calibrated) {t : ℝ} (ht : 0 ≤ t) :
    hiD t * Polarized.height E ≤ hiA t * H E + hiB t * Coordinate.mass E := by
  have hh : Mean E.law (fun p => (X p-x p)*rootWeight p) 0 :=
    Coordinate.general h (f:=fun a => √((1-a.val)⁻¹)) (by fun_prop) (root_int E)
  have he := ((meanH E).scale (hiA t)).add (((mass_mean E).add hh).scale (hiB t))
  rw [add_zero] at he
  refine ((Polarized.soft_mean E).scale (hiD t)).mono he (fun p => ?_)
  have hu := mul_le_mul_of_nonneg_right (scalar (post_ok p) ht)
    (show 0 ≤ rootWeight p from Real.sqrt_nonneg _)
  have hp : Polarized.soft p = (√(post p)-post p)*rootWeight p := rfl
  rw [hp,pointH]
  rw [show 1-post p=X p by unfold post; ring] at hu
  linarith only [hu]

def approxMass (b : ℕ → ℝ) := ∑ j ∈ range right.size, coef right true j * b j^2

theorem mass_test (E : Experiment) :
    Mean E.warning.law (fun p => x p * rule false right true (x p))
      (approxMass (prior E)) := by
  have he := Mean.finite_sum (range right.size)
    (fun j _ => (E.warning.b_mean (l j+1)).scale (coef right true j))
  simp only [Experiment.warning,Experiment.power_b] at he
  refine he.congr (fun p => ?_)
  simp only [rule,mul_sum,Packet.base,Bool.false_eq_true,if_false,l,pow_succ]
  exact sum_congr rfl fun _ _ => by ring

theorem mass_cap {P : Process} {E : Experiment} (hp : E.prior = P.data.ν) :
    Coordinate.mass E.warning ≤ approxMass (prior E) + 1/10^9 := by
  have he := Budget.first hp
  obtain ⟨u,hu,hw⟩ := he.product he
  have hl : 13/10^12*u ≤ 1/10^9 := by linarith only [hw]
  refine le_trans ?_ (add_le_add le_rfl hl)
  refine (mass_mean E.warning).mono ((mass_test E).add (hu.scale (13/10^12))) (fun p => ?_)
  have hh : |rule false right true (x p) - rootWeight p| ≤ 13/10^12 * xGap p^2 :=
    rear_ok true (xr p)
  have hv := (neg_le_abs _).trans hh
  have hh' := mul_le_mul_of_nonneg_left hv (xr p).1
  have hi := mul_le_mul_of_nonneg_right (xr p).2.le (show 0 ≤ 13/10^12*xGap p^2 by positivity)
  change x p * rootWeight p ≤ x p * rule false right true (x p) + 13/10^12*xGap p^2
  linarith only [hh',hi]

end ThreeSat.Tint
