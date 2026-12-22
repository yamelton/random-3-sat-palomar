module
public import ThreeSat.Polarized.Energy
import all ThreeSat.Polarized.Energy
@[expose] public section


/-! Positive Schur vector for the enlarged endpoint. The series, including
the transposed part of the symmetric majorant, uses the original kernel. -/
open MeasureTheory Set Real Finset Filter ThreeSat ThreeSat.Stability ThreeSat.Info
open scoped ComplexConjugate NNReal Classical Topology
noncomputable section

namespace BypassNext
open ThreeSat.Tree ThreeSat.Thin ThreeSat.Extremum ThreeSat.Mellin ThreeSat.Polarized

def hvec (j : ℕ) : ℝ := 528*(3/20:ℝ)^j+462*(1/2:ℝ)^j+10
def target (u w : ℝ) (j : ℕ) :=
  528*row u w (3/20) j + 462*row u w (1/2) j + 10*row u w 1 j

theorem hpos (j : ℕ) : 0 < hvec j := by unfold hvec; positivity
theorem hmin (j : ℕ) : 10 ≤ hvec j := le_add_of_nonneg_left (by positivity)

variable {u w : ℝ} (h : Legal u w)
include h

theorem targ_range (j : ℕ) : target u w j ∈ Icc (0:ℝ) 1000 := by
  have a := row_ok h (show (3/20:ℝ) ∈ Icc (0:ℝ) 1 by constructor <;> norm_num) j
  have b := row_ok h (show (1/2:ℝ) ∈ Icc (0:ℝ) 1 by constructor <;> norm_num) j
  have c := row_ok h (show (1:ℝ) ∈ Icc (0:ℝ) 1 by constructor <;> norm_num) j
  unfold target; constructor <;> linarith only [a.1,a.2,b.1,b.2,c.1,c.2]

theorem targ_anti : Antitone (target u w) := by
  intro i j hij
  unfold target
  gcongr <;> exact row_anti h (by constructor <;> norm_num) hij

theorem series_targ (n : ℕ) {f : ℕ → ℝ} (hf : ∀ i, 0 ≤ f i) :
    series u w n (fun i j => hvec i*f j) ≤ ∑ j ∈ range n, target u w j * f j := by
  let d (a : ℝ) (i j : ℕ) := a^i*f j
  have he (a : ℝ) (ha : a ∈ Icc (0:ℝ) 1) :=
    series_row h ha n (d:=d a) hf (fun _ _ => rfl)
  have hc : (fun i j => hvec i*f j) = (fun i j => 1*(528*d (3/20) i j+462*d (1/2) i j)+10*d 1 i j) :=
    by funext i j; simp only [hvec,d,one_pow]; ring
  rw [hc,series_lin,series_lin,one_mul]
  have hw := he (3/20) (by constructor <;> norm_num)
  have hz := he (1/2) (by constructor <;> norm_num)
  have hy := he 1 ⟨zero_le_one,le_rfl⟩
  simp only [target,add_mul,mul_assoc,sum_add_distrib,← mul_sum]
  linarith only [hw,hz,hy]

omit h in
theorem pair_major (x y : ℝ) (i j : ℕ) :
    x*y ≤ (1/2)*(hvec i*(y^2/hvec j))+(1/2)*(hvec j*(x^2/hvec i)) := by
  have hi := hpos i
  have hj := hpos j
  field_simp
  nlinarith only [sq_nonneg (hvec i*y-hvec j*x)]

theorem schur (n : ℕ) (f : ℕ → ℝ) :
    series u w n (fun i j => f i*f j) ≤
      ∑ j ∈ range n, ((target u w j + target w u j)/2)*(f j^2/hvec j) := by
  have he (j) := div_nonneg (sq_nonneg (f j)) (hpos j).le
  refine (series_mono h n (fun i j => pair_major (f i) (f j) i j)).trans ?_
  rw [series_lin, series_swap n u w (fun i j => hvec j*(f i^2/hvec i))]
  refine (add_le_add (mul_le_mul_of_nonneg_left (series_targ h n he) (by norm_num : (0:ℝ) ≤ 1/2))
    (mul_le_mul_of_nonneg_left (series_targ h.swap n he) (by norm_num : (0:ℝ) ≤ 1/2))).trans_eq ?_
  rw [mul_sum,mul_sum,← sum_add_distrib]
  exact sum_congr rfl fun _ _ => by ring

variable (E : Experiment)

theorem short_upper (n : ℕ) :
    short n u w E ≤ ∑ i ∈ range n, ∑ j ∈ range n,
      ((target u w j + target w u j)/2) * (Info.weight i * E.deficit i j^2/hvec j) := by
  apply sum_le_sum
  intro i _
  refine (mul_le_mul_of_nonneg_left (schur h n (E.deficit i)) (weight_pos i).le).trans_eq ?_
  rw [mul_sum]
  exact sum_congr rfl fun _ _ => by ring

end BypassNext
