module
public import ThreeSat.Reference.GapData
import all ThreeSat.Reference.GapData
public import ThreeSat.FixedLog.Average
import all ThreeSat.FixedLog.Average
@[expose] public section


/-! A logarithmic kernel computes the sum of *all* squared moment
differences with weights 1/i, by a finite double sum. -/
open Set Filter Finset MeasureTheory Real
open scoped NNReal Classical Topology

namespace ThreeSat.Reference

open ThreeSat.Tree ThreeSat.Quadrature ThreeSat.Propagation


noncomputable section

def mom (D : ℤ) (Q : Rule) (i : ℕ) := average D Q (·^i)
def loss (D : ℤ) (Q : Rule) := average D Q (fun x => -log (1-x))
def kernel (D E : ℤ) (Q R : Rule) := loss (D*E) (cross Q R)
def energy (D E : ℤ) (Q R : Rule) :=
  kernel D D Q Q-2*kernel D E Q R+kernel E E R R

variable {Q R : Rule} {D E : ℤ}

theorem log_eval (hd : 0 < D) (hs : OnMsg D Q) :
    HasSum (fun i : ℕ => eval D Q (·^(i+1)) / (i+1:ℝ))
      (eval D Q (fun x => -log (1-x))) := by
  induction Q with
  | nil => simp only [eval_nil,zero_div]; exact hasSum_zero
  | cons p Q ih =>
    obtain ⟨a,b,c⟩ := hs p (List.mem_cons_self ..)
    have h : (0:ℝ) < D := by exact_mod_cast hd
    have hu : |(p.1:ℝ)/D| < 1 := by
      rw [abs_of_nonneg (div_nonneg (by exact_mod_cast a) h.le)]
      exact (div_lt_one h).mpr (by exact_mod_cast b)
    have hh := (Real.hasSum_pow_div_log_of_abs_lt_one hu).mul_left (p.2:ℝ)
    rw [eval_cons]
    refine (hh.add (ih fun _ hp => hs _ (List.mem_cons_of_mem _ hp))).congr_fun fun i => ?_
    dsimp only
    rw [eval_cons,add_div,mul_div_assoc]

theorem kernel_sum (hd : 0 < D) (he : 0 < E) (hs : OnMsg D Q) (ht : OnMsg E R) :
    HasSum (fun i : ℕ => mom D Q (i+1)*mom E R (i+1)/(i+1:ℝ)) (kernel D E Q R) := by
  refine ((log_eval (mul_pos hd he) (on_cross hs ht)).div_const (mass (cross Q R):ℝ)).congr_fun
    fun i => ?_
  dsimp only
  rw [mom,mom,← cross_mom,Propagation.average]
  ring

theorem energy_sum (hd : 0 < D) (he : 0 < E) (hs : OnMsg D Q) (ht : OnMsg E R) :
    HasSum (fun i : ℕ => (mom D Q (i+1)-mom E R (i+1))^2/(i+1:ℝ)) (energy D E Q R) := by
  refine (((kernel_sum hd hd hs hs).sub ((kernel_sum hd he hs ht).mul_left 2)).add
    (kernel_sum he he ht ht)).congr_fun fun i => ?_
  dsimp only
  ring

def approx (e : ℕ) (Q R : Rule) :=
  (pairLog e Q R:ℝ) / ((FixedLog.prec:ℝ) * (mass Q:ℝ) * (mass R:ℝ))

set_option exponentiation.threshold 400 in
theorem kernel_error {n : ℕ} (hn : n ≤ 310) (hd : D*E = 2^n)
    (hs : OnMsg D Q) (ht : OnMsg E R) (hq : 0 < mass Q) (hr : 0 < mass R) :
    |kernel D E Q R - approx n Q R| ≤ FixedLog.eps := by
  have hp : 0 < mass (cross Q R) := by rw [mass_cross]; exact mul_pos hq hr
  have hx := on_cross hs ht
  rw [kernel,loss,hd,approx,mul_assoc,← Int.cast_mul,← mass_cross]
  rw [hd] at hx
  refine FixedLog.avg (g:=fun x => FixedLog.fixed n (2^n-x)) hp (fun p hh => ?_)
  obtain ⟨a,b,c⟩ := hx p hh
  have he := FixedLog.error' hn (sub_pos.mpr b) (sub_le_self _ a)
  refine ⟨c,?_⟩
  simp only [Int.cast_sub,Int.cast_pow,Int.cast_ofNat] at he ⊢
  rw [sub_div,div_self (by positivity)] at he
  exact he

theorem analytic_check (hq : 0 < mass Q) (hr : 0 < mass R) (h : normCheck Q R) :
    approx 260 Q Q-2*approx 195 Q R+approx 130 R R ≤ 2/10^27 := by
  simp only [normCheck,decide_eq_true_eq] at h
  have he : (10:ℝ)^27 * ((pairLog 260 Q Q:ℝ)*(mass R:ℝ)^2 -
        2*(pairLog 195 Q R:ℝ)*mass Q*mass R+(pairLog 130 R R:ℝ)*(mass Q:ℝ)^2) ≤
      2*FixedLog.prec*(mass Q:ℝ)^2*(mass R:ℝ)^2 := by exact_mod_cast h
  have ha : (0:ℝ)< mass Q := by exact_mod_cast hq
  have hb : (0:ℝ)< mass R := by exact_mod_cast hr
  have hp := FixedLog.prec_real
  unfold approx
  field_simp
  linarith only [he]

set_option exponentiation.threshold 400 in
theorem energy_bound (hs : OnMsg square Q) (ht : OnMsg Reference.unit R)
    (hq : 0 < mass Q) (hr : 0 < mass R) (h : normCheck Q R) :
    energy square Reference.unit Q R ≤ 3/10^27 := by
  have a := kernel_error (by decide : 260 ≤ 310) (by norm_num [square]) hs hs hq hq
  have b := kernel_error (by decide : 195 ≤ 310) (by norm_num [square,Reference.unit]) hs ht hq hr
  have c := kernel_error (by decide : 130 ≤ 310) (by norm_num [Reference.unit]) ht ht hr hr
  have d := analytic_check hq hr h
  unfold FixedLog.eps FixedLog.prec at a b c
  unfold energy
  linarith only [(abs_le.mp a).2,(abs_le.mp b).1,(abs_le.mp c).2,d]

end
end ThreeSat.Reference
