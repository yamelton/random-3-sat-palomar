module
public import ThreeSat.Stencil.Tables
import all ThreeSat.Stencil.Tables
public import ThreeSat.Quadrature.Analytic
import all ThreeSat.Quadrature.Analytic
@[expose] public section


/-! A uniform analytic error bound for the interpolation formula. -/
open Set Filter Finset Real Metric
open scoped Classical Topology
noncomputable section

namespace ThreeSat.Stencil

open ThreeSat.Quadrature
set_option exponentiation.threshold 1024

def window := (63:ℝ)/240

def B : ℝ := 10^18
def ε : ℝ := 1/10^18

theorem window_lt : window < 1 := by norm_num [window]
theorem window_pos : 0 < window := by norm_num [window]

theorem cost : B*window^size*(1-window)⁻¹ ≤ ε := by
  norm_num [B,window,size,ε]

theorem tail {F : ℂ → ℂ} (hd : DifferentiableOn ℂ F (closedBall 0 1))
    (hf : ∀ z ∈ closedBall (0:ℂ) 1, ‖F z‖ ≤ B) :
    ∃ c : ℕ → ℝ, ∀ x : ℝ, |x| ≤ window →
      |(F x).re - ∑ j ∈ range size, c j * x^j| ≤ ε := by
  obtain ⟨c,hc,hs⟩ := power_expansion hd hf
  refine ⟨c,fun x hx => ?_⟩
  have he := (hasSum_nat_add_iff' size).mpr (hs x (hx.trans_lt window_lt))
  have hi := (hasSum_geometric_of_lt_one window_pos.le window_lt).mul_left (B*window^size)
  rw [← Real.norm_eq_abs]
  refine (he.norm_le_of_bounded hi fun i => ?_).trans cost
  rw [Real.norm_eq_abs,abs_mul,abs_pow, mul_assoc B,← pow_add]
  rw [add_comm size]
  exact mul_le_mul (hc _) (pow_le_pow_left₀ (abs_nonneg _) hx _) (by positivity)
    (by norm_num [B])

end ThreeSat.Stencil

