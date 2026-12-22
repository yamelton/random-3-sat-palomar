module
public import ThreeSat.Polarized.Kernel
import all ThreeSat.Polarized.Kernel
@[expose] public section


/-! The three geometric columns used for the positive matrix test. -/
open MeasureTheory Set Real Finset Filter ThreeSat.Stability ThreeSat.Info
open scoped ComplexConjugate NNReal Classical Topology
noncomputable section

namespace ThreeSat.Polarized

open ThreeSat.Tree ThreeSat.Thin ThreeSat.Extremum ThreeSat.Blind ThreeSat.Mellin


variable {u w a : ℝ} (h : Legal u w) (ha : a ∈ Icc (0:ℝ) 1)
include h ha

theorem series_row (n : ℕ) {d : Array2} {f : ℕ → ℝ} (hf : ∀ i, 0 ≤ f i)
    (hd : ∀ i j, d i j = a^i*f j) :
    series u w n d ≤ ∑ j ∈ range n, row u w a j * f j := by
  induction n generalizing f d with
  | zero => simp [series]
  | succ n ih =>
    let g (j : ℕ) := u*a*f j+(w+free u w*a)*f (j+1)
    have hg (j : ℕ) : 0 ≤ g j := add_nonneg
      (mul_nonneg (mul_nonneg h.left ha.1) (hf _))
      (mul_nonneg (add_nonneg h.right (mul_nonneg h.free_pos.le ha.1)) (hf _))
    rw [series,hd,pow_zero,one_mul]
    refine le_trans (add_le_add (le_refl _) (ih hg ?_)) ?_
    · intro i j
      simp only [hd,g,pow_succ]; ring
    let r := row u w a
    have hz : r 0 * f 0 = free u w * f 0 + u*a*r 0*f 0 := by
      linear_combination f 0 * (row_start h ha)
    have hs (j : ℕ) : r (j+1)*f (j+1) =
        u*a*r (j+1)*f (j+1) + (w+free u w*a)*r j*f (j+1) := by
      linear_combination f (j+1) * (row_step h ha j)
    have he : (∑ j ∈ range (n+1), r j * f j) =
        free u w * f 0 + (∑ j ∈ range n, r j * g j) + u*a*r n*f n := by
      rw [sum_range_succ' (fun j => r j*f j),hz]
      simp_rw [hs]
      simp only [sum_add_distrib,show ∀ j, r j*g j =
        u*a*r j*f j + (w+free u w*a)*r j*f (j+1) by intro j; unfold g; ring]
      have := sum_range_succ' (fun j => u*a*r j*f j) n
      rw [sum_range_succ] at this
      linarith only [this]
    exact (le_add_of_nonneg_right (mul_nonneg
      (mul_nonneg (mul_nonneg h.left ha.1) (row_ok h ha n).1) (hf _))).trans_eq he.symm

omit ha

theorem series_targ (n : ℕ) {f : ℕ → ℝ} (hf : ∀ i, 0 ≤ f i) :
    series u w n (fun i j => hvec i*f j) ≤ ∑ j ∈ range n, target u w j * f j := by
  let d (a : ℝ) (i j : ℕ) := a^i*f j
  have he (a : ℝ) (ha : a ∈ Icc (0:ℝ) 1) :=
    series_row h ha n (d:=d a) hf (fun _ _ => rfl)
  have hc : (fun i j => hvec i*f j) = (fun i j => 1*(28*d 0 i j+69*d (9/20) i j)+3*d 1 i j) :=
    by funext i j; simp only [hvec,d,one_pow]; ring
  rw [hc,series_lin,series_lin,one_mul]
  have hw := he 0 ⟨le_rfl,zero_le_one⟩
  have hz := he (9/20) (by constructor <;> norm_num)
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

end ThreeSat.Polarized
