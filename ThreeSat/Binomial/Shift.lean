module
public import ThreeSat.Binomial.Columns
import all ThreeSat.Binomial.Columns
@[expose] public section


/-! A shift identity and bounds for polynomial columns in a strip.
The first two factors in a numerator column are treated separately. -/
open MeasureTheory Set Real Finset Filter ThreeSat.Stability ThreeSat.Info
open scoped ComplexConjugate NNReal Classical Topology
noncomputable section

namespace ThreeSat.Binomial

open ThreeSat.Tree ThreeSat.Thin ThreeSat.Extremum ThreeSat.Blind

open ThreeSat.Mellin

variable {a : ℝ} {w z : ℂ}

theorem recur (z : ℂ) (n : ℕ) :
    ((n:ℂ)+1)*coeff z (n+1) = ((n:ℂ)-z)*coeff z n := by
  rw [coeff]
  have hn : (n:ℂ)+1 ≠ 0 := by exact_mod_cast Nat.succ_ne_zero n
  field_simp

theorem shift (z w : ℂ) (n : ℕ) :
    coeff (z+w) n = ∑ i ∈ range (n+1), coeff z i * coeff w (n-i) := by
  induction n with
  | zero => simp
  | succ n ih =>
    have hn : (n:ℂ)+1 ≠ 0 := by exact_mod_cast Nat.succ_ne_zero n
    apply mul_left_cancel₀ hn
    rw [recur,ih,mul_sum]
    let f (i : ℕ) := coeff z i * coeff w (n+1-i)
    have he (i : ℕ) (hi : i ∈ range (n+1)) :
        ((n:ℂ)-(z+w))*(coeff z i*coeff w (n-i)) =
          ((i:ℂ)+1)*f (i+1)+(n+1-i:ℂ)*f i := by
      have hh := Finset.mem_range.mp hi
      have ha := recur w (n-i)
      rw [Nat.cast_sub (by omega : i ≤ n),show n-i+1=n+1-i by omega] at ha
      unfold f
      rw [Nat.add_sub_add_right]
      linear_combination -(coeff w (n-i)) * (recur z i) - coeff z i*ha
    rw [sum_congr rfl he,sum_add_distrib]
    have hl : ∑ i ∈ range (n+1), ((i:ℂ)+1)*f (i+1) =
        ∑ i ∈ range (n+1+1), (i:ℂ)*f i := by
      rw [sum_range_succ' _ (n+1)]
      simp
    have hr : ∑ i ∈ range (n+1), (n+1-i:ℂ)*f i =
        ∑ i ∈ range (n+1+1), (n+1-i:ℂ)*f i := by
      rw [sum_range_succ _ (n+1)]; simp
    rw [hl,hr,← sum_add_distrib,mul_sum]
    exact sum_congr rfl fun i _ => by unfold f; ring

theorem coeff_le (hz : ‖z‖ ≤ 1) (n : ℕ) : ‖coeff z n‖ ≤ 1 := by
  induction n with
  | zero => simp
  | succ n ih =>
    have he := congrArg (fun x : ℂ => ‖x‖) (recur z n)
    have hp : ‖(n:ℂ)+1‖ = (n:ℝ)+1 := by
      rw [← Complex.ofReal_natCast,← Complex.ofReal_one,← Complex.ofReal_add,
        Complex.norm_real,Real.norm_eq_abs,abs_of_pos (by positivity)]
    dsimp only at he
    rw [norm_mul,norm_mul,hp] at he
    apply le_of_mul_le_mul_left _ (by positivity : 0 < (n:ℝ)+1)
    rw [he,mul_one]
    exact (mul_le_of_le_one_right (norm_nonneg _) ih).trans ((norm_sub_le _ _).trans
      (add_le_add (by simp) hz))

theorem coeff_sym (z : ℂ) (n : ℕ) : coeff (conj z) n = conj (coeff z n) := by
  induction n with
  | zero => simp
  | succ n ih => simp [coeff,ih]

theorem coeff_factor (z : ℂ) (n : ℕ) :
    coeff z (n+2) = z*(z-1)*Info.weight n*coeff (z-2) n := by
  induction n with
  | zero => norm_num [coeff,Info.weight]; ring
  | succ n ih =>
    rw [show n+1+2=n+2+1 by omega,coeff,ih,coeff]
    unfold Info.weight
    push_cast
    have ha : (n:ℂ)+1 ≠ 0 := by exact_mod_cast Nat.succ_ne_zero n
    have hb : (n:ℂ)+1+1 ≠ 0 := by exact_mod_cast Nat.succ_ne_zero (n+1)
    have hc : (n:ℂ)+1+2 ≠ 0 := by exact_mod_cast (show n+1+2 ≠ 0 by omega)
    rw [show (n:ℂ)+2+1=n+1+2 by ring,show (n:ℂ)+2=n+1+1 by ring]
    field_simp
    ring

theorem weight_mono {i n : ℕ} (hi : i ≤ n) : Info.weight n ≤ Info.weight i := by
  unfold Info.weight
  have hh : (i:ℝ) ≤ n := by exact_mod_cast hi
  exact one_div_le_one_div_of_le (by positivity) (mul_le_mul (by linarith) (by linarith)
    (by positivity) (by positivity))

end ThreeSat.Binomial
