module
public import ThreeSat.Packet.Sample
import all ThreeSat.Packet.Sample
@[expose] public section


/-! Uniform analytic error estimates for the two scalar functions. -/
open Set Filter Finset Real Metric
open scoped Classical Topology
noncomputable section

namespace ThreeSat.Packet

open ThreeSat.Stencil ThreeSat.Enclosure
open scoped ComplexConjugate
set_option exponentiation.threshold 1024

namespace Smooth

theorem basic (a : Bool) (n : ℕ) :
    Smooth (fun x => (base a n (1-exp (-x)):ℂ)) 2 := by
  cases a
  · simpa only [base,Bool.false_eq_true,if_false,Complex.ofReal_pow]
      using (powers n).mono (by norm_num : (1:ℝ) ≤ 2)
  · simpa only [base,if_true,Complex.ofReal_sub,Complex.ofReal_pow,pow_one,one_add_one_eq_two]
      using (powers n).sub (powers 1)

theorem one : Smooth (fun _ => (1:ℂ)) 1 := by simpa using const 1

theorem negExp : Smooth (fun x => (exp (-x):ℂ)) 9 := by
  simpa only [mul_one] using waveR (b:=1) (by constructor <;> norm_num)

theorem mode_smooth (a : Bool) :
    Smooth (fun x => (mode a x:ℂ)) 81 := by
  cases a
  · simpa [mode] using (negExp.mul negExp).mono (by norm_num : (9:ℝ)*9 ≤ 81)
  · simpa [mode] using one.mono (by norm_num : (1:ℝ) ≤ 81)

theorem factor_smooth (a b : Bool) :
    Smooth (fun x => (factor a b x:ℂ)) 729 := by
  rcases a with _|_
  · cases b
    · simpa [factor] using ((mode_smooth false).mul negExp).mono (by norm_num : (81:ℝ)*9 ≤ 729)
    · simpa [factor] using (mode_smooth false).mono (by norm_num : (81:ℝ) ≤ 729)
  · simpa [factor] using one.mono (by norm_num : (1:ℝ) ≤ 729)

theorem desired_smooth (a b : Bool) :
    Smooth (fun x => (desired a b x:ℂ)) 100 := by
  cases a
  · cases b
    · simpa [desired] using (negExp.mul negExp).mono (by norm_num : (9:ℝ)*9 ≤ 100)
    · simpa [desired] using (waveR (b:=3/2) (by constructor <;> norm_num)).mono
        (by norm_num : (9:ℝ) ≤ 100)
  · cases b
    · simpa [desired] using (entropy.scale (-1)).mono
        (by norm_num : ‖(-1:ℂ)‖*9 ≤ 100)
    · have h := (negExp.sub (waveR (b:=2/3) (by constructor <;> norm_num))).scale 3
      simpa [desired,mul_comm (3:ℂ)] using h.mono (by norm_num : ‖(3:ℂ)‖*(9+9) ≤ 100)

theorem rule_smooth {N : Nodes} {a : Bool} (h : shape a N = true) (b : Bool) :
    Smooth (fun x => (rule a N b (1-exp (-x)):ℂ)) (4*10^10) := by
  have he (i) (hi : i ∈ range N.size) :
      Smooth (fun x => (coef N b i:ℂ) * base a (deg N i) (1-exp (-x))) (2*10^8) := by
    refine ((basic a (deg N i)).scale (coef N b i)).mono ?_
    have hw := coef_mem h (mem_range.mp hi) b
    rw [Complex.norm_real,Real.norm_eq_abs,abs_of_pos hw.1]; linarith [hw.2]
  have hw := sum (v:=fun i x => (coef N b i:ℂ)*base a (deg N i) (1-exp (-x)))
    (m:=fun _ => 2*10^8) (range N.size) he
  simp only [rule,Complex.ofReal_sum,Complex.ofReal_mul]
  refine hw.mono ?_
  rw [sum_const,card_range,nsmul_eq_mul]
  linarith only [show (N.size:ℝ) ≤ 200 from by exact_mod_cast (shape_ok h).2.1]

end Smooth

theorem admits {N : Nodes} {a : Bool} (h : shape a N = true) (b : Bool) :
    Admits (fun x => (deviation a N b x:ℂ)) := by
  simp only [deviation,Complex.ofReal_sub,Complex.ofReal_mul]
  exact (((Smooth.factor_smooth a b).mul (Smooth.rule_smooth h b)).sub
    (Smooth.desired_smooth a b)).done (by norm_num [B])

def fee (a b : Bool) : ℝ := if b then 13/10^12 else if a then 25/10^13 else 13/10^13

theorem small {N : Nodes} {a : Bool} (h : shape a N = true) (ht : pass a N = true)
    (b : Bool) {x : ℝ} (hx : x ∈ Icc (0:ℝ) (limit a)) :
    |deviation a N b x| ≤ fee a b := by
  refine (Stencil.scalar (admits h b) ?_ (test ht b) hx).trans ?_ <;>
    cases a <;> cases b <;> norm_num [tol,ε,fee]

end ThreeSat.Packet
