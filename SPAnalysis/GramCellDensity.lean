module
public import SPAnalysis.SingularLimits
import all SPAnalysis.SingularLimits
public import SPAnalysis.FrequencyTail
import all SPAnalysis.FrequencyTail
@[expose] public section


noncomputable section
open Set
namespace SurveyPropagation.Fourier

private theorem sinh_tangent {x : ℝ} (hx : 0≤x) : Real.sinh x≤x*Real.cosh x := by
  let f (s : ℝ) := s*Real.cosh s-Real.sinh s
  have deriv (s : ℝ) : HasDerivAt f (s*Real.sinh s) s := by
    convert! (((hasDerivAt_id s).mul (Real.hasDerivAt_cosh s)).sub (Real.hasDerivAt_sinh s)) using 1 <;> dsimp [f] <;> ring
  have hm : MonotoneOn f (Ici 0) := monotoneOn_of_hasDerivWithinAt_nonneg (convex_Ici _)
    (show Continuous f by unfold f; fun_prop).continuousOn (fun s _ => (deriv s).hasDerivWithinAt)
    (fun s hs => mul_nonneg (interior_subset hs) (Real.sinh_nonneg_iff.mpr (interior_subset hs)))
  have h := hm (Set.mem_Ici.mpr (le_refl (0:ℝ))) (Set.mem_Ici.mpr hx) hx
  simpa [f] using h

private theorem ratio_antitone : AntitoneOn (fun t : ℝ => t/Real.sinh (Real.pi*t)) (Ioi 0) := by
  let d (t : ℝ) := (Real.sinh (Real.pi*t)-t*(Real.cosh (Real.pi*t)*Real.pi))/(Real.sinh (Real.pi*t))^2
  have deriv (t : ℝ) (ht : 0<t) : HasDerivAt (fun s : ℝ => s/Real.sinh (Real.pi*s)) (d t) t := by
    have den := (Real.hasDerivAt_sinh (Real.pi*t)).comp t ((hasDerivAt_id t).const_mul Real.pi)
    convert! (hasDerivAt_id t).div den (Real.sinh_pos_iff.mpr (mul_pos Real.pi_pos ht)).ne' using 1 <;> dsimp [d] <;> ring
  have ht (t : ℝ) (h : t∈interior (Ioi (0:ℝ))) : 0<t := interior_subset h
  apply antitoneOn_of_hasDerivWithinAt_nonpos (convex_Ioi _) (fun t h => (deriv t h).continuousAt.continuousWithinAt)
    (fun t h => (deriv t (ht t h)).hasDerivWithinAt)
  intro t h
  exact div_nonpos_of_nonpos_of_nonneg (by linarith only [sinh_tangent (mul_nonneg Real.pi_pos.le (ht t h).le)]) (sq_nonneg _)

def cellBase (n : ℕ) (b : ℝ) :=
  let u := Real.exp (-Real.pi*b)
  if n=1 then 4*u/(1+u^2) else (if n=0 then 4 else 2)*b*u/(1-u^2)

private theorem one_at (b : ℝ) : cellBase 1 b=density 1 b := by
  rw [density_one,Real.cosh_eq]
  simp only [cellBase,if_true,neg_mul]
  rw [Real.exp_neg]
  have p := Real.exp_pos (Real.pi*b)
  field_simp [p.ne']; ring

private theorem two_at {b : ℝ} (bp : 0<b) : cellBase 2 b=b/Real.sinh (Real.pi*b) := by
  have x := mul_pos Real.pi_pos bp
  have e := Real.one_lt_exp_iff.mpr x
  simp only [cellBase,show (2:ℕ)≠1 by decide,show (2:ℕ)≠0 by decide,if_false,neg_mul,Real.exp_neg,Real.sinh_eq]
  have ep := Real.exp_pos (Real.pi*b)
  have sq : (Real.exp (Real.pi*b))^2≠1 := by nlinarith only [e,mul_pos (sub_pos.mpr e) (add_pos ep (by norm_num : (0:ℝ)<1))]
  field_simp [ep.ne']

theorem one_cell_bound {a b : ℝ} (a0 : 0≤a) (ab : a≤b) : cellBase 1 b≤density 1 a := by
  rw [one_at,density_one,density_one]
  exact div_le_div_of_nonneg_left (by norm_num) (Real.cosh_pos _) (Real.cosh_le_cosh.mpr (by
    rw [abs_of_nonneg (mul_nonneg Real.pi_pos.le a0),abs_of_nonneg (mul_nonneg Real.pi_pos.le (a0.trans ab))]
    exact mul_le_mul_of_nonneg_left ab Real.pi_pos.le))

theorem two_cell_bound {a b : ℝ} (a0 : 0<a) (ab : a≤b) : cellBase 2 b≤density 2 a := by
  have val := recurrence0 a a0.ne'
  rw [density_zero a0] at val
  have sp := (Real.sinh_pos_iff.mpr (mul_pos Real.pi_pos a0))
  have eqn : density 2 a=a/Real.sinh (Real.pi*a) := by field_simp [sp.ne',a0.ne'] at val ⊢; nlinarith
  rw [two_at (a0.trans_le ab),eqn]; exact ratio_antitone a0 (a0.trans_le ab) ab

theorem zero_cell_bound {a b : ℝ} (a0 : 0<a) (ab : a≤b) : cellBase 0 b≤a^2*density 0 a := by
  have eqn : cellBase 0 b=2*cellBase 2 b := by dsimp [cellBase]; ring
  rw [eqn,mul_comm (a^2),recurrence0 a a0.ne']; exact mul_le_mul_of_nonneg_left (two_cell_bound a0 ab) (by norm_num)

/-- Propagate a lower density weight across two modes using the left
endpoint of a frequency cell, with its base weight evaluated on the right. -/
theorem lift_cell_bound {l t W : ℝ} (n : ℕ) (l0 : 0≤l) (lt : l≤t) (tp : 0<t)
    (w : W≤density n t) :
    W*((n:ℝ)^2/4+l^2)/(((n:ℝ)+1)*((n:ℝ)+2))≤density (n+2) t := by
  have nz : node n t≠0 := by intro h; exact tp.ne' (by simpa [node] using congrArg Complex.im h)
  rw [density_step n t nz]
  apply div_le_div_of_nonneg_right _ (by positivity)
  refine mul_le_mul w ?_ (by positivity) (density_nonneg ..)
  linarith only [pow_le_pow_left₀ l0 lt 2]

end SurveyPropagation.Fourier
