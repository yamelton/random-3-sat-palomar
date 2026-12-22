module
public import ThreeSat.Matching.Limits
import all ThreeSat.Matching.Limits
public import ThreeSat.Matching.Ways
import all ThreeSat.Matching.Ways
public import Mathlib.Analysis.SpecialFunctions.Log.NegMulLog
@[expose] public section


/-! Factorial asymptotics. We cancel the terms involving the logarithm
of the scale exactly, without requiring any speed of convergence. -/
open Filter Finset ThreeSat.Discrete Real ThreeSat.Matching
open scoped Classical Topology
noncomputable section

namespace ThreeSat.Encode

def stir (x : ℝ) := x * log x - x
def remainder (n : ℕ) := log (n.factorial:ℝ) - stir n

theorem stir_succ (n : ℕ) (hn : 0 < n) :
    remainder (n+1) = remainder n + (1 - n*log (((n:ℝ)+1) / n)) := by
  unfold remainder stir
  rw [Nat.factorial_succ,Nat.cast_mul,Nat.cast_succ,log_mul
    (by positivity) (by exact_mod_cast (Nat.factorial_pos n).ne'),log_div (by positivity) (by positivity)]
  ring

theorem rem_est {n : ℕ} (hn : 0 < n) :
    0 ≤ remainder n ∧ remainder n ≤ 1 + log n := by
  induction n, hn using Nat.le_induction with
  | base => norm_num [remainder,stir]
  | succ n hn ih =>
    have hn' : 0 < (n:ℝ) := by exact_mod_cast hn
    have hu := mul_le_mul_of_nonneg_left (log_le_sub_one_of_pos
      (show 0 < ((n:ℝ)+1)/n by positivity)) hn'.le
    rw [mul_sub,mul_div_cancel₀ _ hn'.ne',mul_one] at hu
    have hl := mul_le_mul_of_nonneg_left (one_sub_inv_le_log_of_pos
      (show 0 < ((n:ℝ)+1)/n by positivity)) (by positivity : 0 ≤ (n:ℝ)+1)
    rw [inv_div,mul_sub,mul_div_cancel₀ _ (by positivity),mul_one] at hl
    have he := log_div (by positivity : (n:ℝ)+1 ≠ 0) hn'.ne'
    rw [stir_succ _ hn,Nat.cast_succ]
    constructor <;> linarith only [hu,hl,he,ih.1,ih.2]

variable {α ι : Type*} {l : Filter α} {N : α → ℝ} {n : α → ℕ} {a : ℝ}

theorem int_top (hN : Tendsto N l atTop) (ha : 0 < a)
    (h : Tendsto (fun z => (n z:ℝ)/N z) l (𝓝 a)) : Tendsto n l atTop := by
  refine (tendsto_natCast_atTop_iff (R := ℝ)).mp ((hN.atTop_mul_pos ha h).congr' ?_)
  filter_upwards [hN.eventually (eventually_gt_atTop 0)] with z hz
  exact mul_div_cancel₀ _ hz.ne'

theorem rem_zero (hN : Tendsto N l atTop) (ha : 0 < a)
    (h : Tendsto (fun z => (n z:ℝ)/N z) l (𝓝 a)) :
    Tendsto (fun z => remainder (n z) / N z) l (𝓝 0) := by
  have hn := int_top hN ha h
  have hl : Tendsto (fun z => log (n z) / (n z:ℝ)) l (𝓝 0) := by
    simpa only [Real.rpow_one,Function.comp_def] using
      ((isLittleO_log_rpow_atTop zero_lt_one).tendsto_div_nhds_zero.comp
       (tendsto_natCast_atTop_atTop.comp hn))
  have hg := (hN.const_div_atTop 1).add (hl.mul h)
  rw [zero_mul,add_zero] at hg
  apply squeeze_zero_norm' _ hg
  filter_upwards [hn.eventually (eventually_gt_atTop 0),hN.eventually (eventually_gt_atTop 0)]
    with z hz h'
  rw [Real.norm_eq_abs,abs_of_nonneg (div_nonneg (rem_est hz).1 h'.le),
    ← mul_div_assoc,div_mul_cancel₀ _ (by positivity),← add_div]
  exact div_le_div_of_nonneg_right (rem_est hz).2 h'.le

def centered (N : ℝ) (n : ℕ) := log (n.factorial:ℝ) - n*log N

theorem fac_limit (hN : Tendsto N l atTop) (ha : 0 < a)
    (h : Tendsto (fun z => (n z:ℝ)/N z) l (𝓝 a)) :
    Tendsto (fun z => centered (N z) (n z)/N z) l (𝓝 (stir a)) := by
  have hh := ((h.mul (h.log ha.ne')).sub h).add (rem_zero hN ha h)
  rw [add_zero] at hh
  refine hh.congr' ?_
  filter_upwards [(int_top hN ha h).eventually (eventually_gt_atTop 0),
    hN.eventually (eventually_gt_atTop 0)] with z hz h'
  unfold centered remainder stir
  rw [log_div (by positivity) h'.ne']
  ring

end ThreeSat.Encode

