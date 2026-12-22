module
public import ThreeSat.Mellin.Real
import all ThreeSat.Mellin.Real
@[expose] public section


/-! The binomial coefficients used in both transforms, with signs
chosen for the expansion of a power of one minus the variable. -/
open MeasureTheory Set Real Finset Filter ThreeSat.Stability ThreeSat.Info
open scoped ComplexConjugate NNReal Classical Topology
noncomputable section

namespace ThreeSat.Binomial

open ThreeSat.Tree ThreeSat.Thin ThreeSat.Extremum ThreeSat.Blind

open ThreeSat.Mellin

def coeff (z : ℂ) : ℕ → ℂ
  | 0 => 1
  | n+1 => coeff z n * (n-z)/(n+1:ℂ)

@[simp] theorem coeff_zero (z : ℂ) : coeff z 0 = 1 := rfl
@[simp] theorem coeff_one (z : ℂ) : coeff z 1 = -z := by simp [coeff]

@[fun_prop] theorem coeff_m (n : ℕ) : Measurable (fun z : ℂ => coeff z n) := by
  induction n with
  | zero => exact measurable_const
  | succ n ih => simp only [coeff]; fun_prop

theorem slit {x : ℂ} (hx : x ∈ Metric.ball (0:ℂ) 1) : 1-x ∈ Complex.slitPlane := by
  left
  simp only [Metric.mem_ball,dist_zero_right] at hx
  simpa only [Complex.sub_re,Complex.one_re,sub_pos] using (Complex.re_le_norm x).trans_lt hx

theorem derivs (z : ℂ) (n : ℕ) {x : ℂ} (hx : x ∈ Metric.ball (0:ℂ) 1) :
    iteratedDeriv n (fun t : ℂ => (1-t)^z) x = (n.factorial:ℂ)*coeff z n*(1-x)^(z-n) := by
  induction n generalizing x with
  | zero => simp
  | succ n ih =>
    have he : iteratedDeriv n (fun t : ℂ => (1-t)^z) =ᶠ[𝓝 x]
        fun t => (n.factorial:ℂ)*coeff z n*(1-t)^(z-n) :=
      by filter_upwards [Metric.isOpen_ball.mem_nhds hx] with _ ht using ih ht
    rw [iteratedDeriv_succ,he.deriv_eq]
    have hd := ((hasDerivAt_id' x).const_sub 1).cpow_const
      (c := z-n) (slit hx)
    rw [(hd.const_mul ((n.factorial:ℂ)*coeff z n)).deriv,Nat.factorial_succ,coeff]
    push_cast
    rw [show z-((n:ℂ)+1)=z-n-1 by ring]
    have hn : (n:ℂ)+1 ≠ 0 := by exact_mod_cast Nat.succ_ne_zero n
    field_simp
    ring

theorem power_sum (z : ℂ) {t : ℂ} (ht : ‖t‖ < 1) :
    HasSum (fun n => coeff z n * t^n) ((1-t)^z) := by
  have hd : DifferentiableOn ℂ (fun x : ℂ => (1-x)^z) (Metric.ball 0 1) :=
    fun x hx => (((hasDerivAt_id' x).const_sub 1).cpow_const
      (c := z) (slit hx)).differentiableAt.differentiableWithinAt
  refine (Complex.hasSum_taylorSeries_on_ball hd
    (show t ∈ Metric.ball (0:ℂ) 1 by simpa using ht)).congr_fun fun n => ?_
  rw [derivs z n (Metric.mem_ball_self zero_lt_one),sub_zero,sub_zero,Complex.one_cpow,
    smul_eq_mul,smul_eq_mul]
  have hn : (n.factorial:ℂ) ≠ 0 := by exact_mod_cast (Nat.factorial_ne_zero n)
  field_simp

end ThreeSat.Binomial
