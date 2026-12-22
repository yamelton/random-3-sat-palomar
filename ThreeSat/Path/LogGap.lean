module
public import ThreeSat.Path.Combined
import all ThreeSat.Path.Combined
@[expose] public section


open Real MeasureTheory Set ThreeSat.Stability ThreeSat.Tree
noncomputable section

namespace ThreeSat.Path

theorem sq_le_sinh (x : ℝ) : x^2 ≤ sinh x ^ 2 := by
  rcases le_total 0 x with h|h
  · exact pow_le_pow_left₀ h (Real.self_le_sinh_iff.mpr h) _
  · have hn := neg_nonneg.mpr h
    simpa only [sinh_neg,neg_sq] using
      pow_le_pow_left₀ hn (Real.self_le_sinh_iff.mpr hn) 2

theorem sq_exp (x : ℝ) : x^2 ≤ exp x + exp (-x) - 2 := by
  have he : 4*sinh (x/2)^2 = exp x + exp (-x) - 2 := by
    have h₀ : exp (x/2) * exp (-(x/2)) = 1 := by rw [← exp_add,add_neg_cancel,exp_zero]
    have h₁ : exp (x/2)^2 = exp x := by rw [sq,← exp_add,add_halves]
    have h₂ : exp (-(x/2))^2 = exp (-x) := by rw [sq,← exp_add,← neg_add,add_halves]
    rw [sinh_eq]
    linarith only [h₀,h₁,h₂]
  linarith only [he,sq_le_sinh (x/2)]

theorem log_ratio {a b : ℝ} (ha : 0 < a) (hb : 0 < b) :
    (log a-log b)^2 ≤ (a-b)^2*(a⁻¹*b⁻¹) := by
  have h := sq_exp (log a-log b)
  rw [neg_sub,exp_sub,exp_sub,exp_log ha,exp_log hb] at h
  refine h.trans_eq ?_
  field_simp
  ring

def logGap (x : Msg) := -log (1-x.val)
def logCost (s : Couple) := (logGap s.1-logGap s.2)^2
def distance (s : Couple) := logCost s + radial s

@[fun_prop] theorem distance_meas : Measurable distance := by
  unfold distance logCost logGap
  fun_prop

theorem distance_nonneg (s : Couple) : 0 ≤ distance s := add_nonneg (sq_nonneg _) (rn _)

theorem log_odds (s : Couple) : logCost s ≤ odds s := by
  have he := log_ratio (sub_pos.mpr s.1.2.2) (sub_pos.mpr s.2.2.2)
  rw [show (1-s.1.val)-(1-s.2.val) = -(s.1.val-s.2.val) by ring,neg_sq] at he
  rw [logCost,logGap,logGap,← neg_sub',neg_sq]
  exact he

theorem distance_le (P : ThreeSat.Tree.Process) {δ : ℝ} (hδ : 0 < δ) (s : Couple) : distance s ≤ control P δ s :=
  le_trans (add_le_add_right ((log_odds s).trans (le_add_of_nonneg_left (cn P s))) _)
    (control_dominates P hδ s)

theorem product_le (P : ThreeSat.Tree.Process) {δ : ℝ} (hδ : 0 < δ) (v : Msg) (s : Couple) :
    distance (slot v s) ≤ control P δ s := by
  have h₀ := (log_odds (slot v s)).trans (slot_odds v s)
  have h₁ : radial (slot v s) ≤ radial s := (radial_slot v s).trans_le
    (mul_le_of_le_one_left (rn s) v.2.2.le)
  exact (add_le_add (h₀.trans (le_add_of_nonneg_left (cn P s))) h₁).trans (control_dominates P hδ s)

end ThreeSat.Path
