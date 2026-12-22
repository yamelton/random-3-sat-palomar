module
public import CertifiedDecision
public import ThreeSat.Prior.Limits
import all ThreeSat.Prior.Limits
public meta import ThreeSat.Prior.Limits
@[expose] public section


/-! The budget of the zeroth column controls every mixed moment,
by monotonicity in both orders. -/
open Set Filter Finset Real Metric
open scoped Classical Topology
noncomputable section

namespace ThreeSat.Prior

open ThreeSat.Stencil ThreeSat.Enclosure ThreeSat.Packet ThreeSat.Linear
open scoped ComplexConjugate
set_option exponentiation.threshold 1024

open MeasureTheory ThreeSat.Info ThreeSat.Tree ThreeSat.Mellin ThreeSat.Thin ThreeSat.Coordinate
open scoped NNReal

open ThreeSat.Radar ThreeSat.Analytic ThreeSat.Spectrum ThreeSat.Weights

open ThreeSat.Stability ThreeSat.Hardy ThreeSat.Reference ThreeSat.Quadrature ThreeSat.Mesh

open ThreeSat.Blind ThreeSat.Tint


theorem first_zero : l 0 = 0 := by record_decision
theorem right_zero : 0 < right.size := (shape_ok form_right).1

theorem T_pos {i j : ℕ} (hi : i < left.size) (hj : j < right.size) :
    0 < T i j := mul_pos (s_pos form_left hi) (s_pos form_right hj)

theorem F_pos {i j : ℕ} (hi : i < left.size) (hj : j < right.size) :
    0 < F i j := mul_pos (T_pos hi hj) (mul_pos (amp_pos form_left hi) (amp_pos form_right hj))

theorem square_T (i j : ℕ) : T i j^2 = Packet.W i j := by simp only [T,mul_pow,Packet.W,w]

def gain (E : Experiment) (i j : ℕ) :=
  T i j * F i j * (Packet.C E i j^2 - Packet.C (diag E) i j^2)

def wt (i : ℕ) := T i 0*F i 0
def allowed (i k : ℕ) := if n k ≤ n i then wt k else 0
def net (i : ℕ) := ∑ k ∈ range left.size, allowed i k
def offset (E : Experiment) (i : ℕ) :=
  ∑ k ∈ range left.size, allowed i k * Packet.C (diag E) k 0^2

variable {E : Experiment} {i j k : ℕ} {P : PriorTable} {U : Process} {a : ℝ}

theorem C_lower (h : E.Calibrated) (hi : i < left.size) (j : ℕ) :
    C (diag E) i j ≤ C E i j := by
  have hn := first _ hi
  obtain ⟨m,hm⟩ : ∃ m, n i=m+1 := ⟨n i-1, by omega⟩
  rw [Packet.C,diag_c,Packet.C,hm]
  exact E.c_lower h _ _

theorem C_upper (h : E.Calibrated) (hi : i < left.size) (j : ℕ) :
    C E i j ≤ Packet.prior E j := by
  have hn := first _ hi
  obtain ⟨m,hm⟩ : ∃ m, n i=m+1 := ⟨n i-1, by omega⟩
  rw [Packet.C,hm,Packet.prior,← h]
  exact E.c_upper _ _

theorem gain_nn (h : E.Calibrated) (hi : i < left.size) (hj : j < right.size) :
    0 ≤ gain E i j :=
  mul_nonneg (mul_nonneg (T_pos hi hj).le (F_pos hi hj).le)
    (sub_nonneg.mpr (pow_le_pow_left₀ ((diag E).c_range _ _).1 (C_lower h hi _) _))

theorem row (h : E.Calibrated) (hk : k < left.size) (i j : ℕ) :
    allowed i k * C E i j^2 - allowed i k * C (diag E) k 0^2 ≤
      ∑ m ∈ range right.size, gain E k m := by
  have he := single_le_sum (f:=gain E k) (s:=range right.size)
    (fun m hm => gain_nn h hk (mem_range.mp hm)) (mem_range.mpr right_zero)
  refine le_trans ?_ he
  unfold allowed
  split
  next hn =>
    have hv : C E i j ≤ C E k 0 :=
      Curvature.c_mono E hn (by rw [first_zero]; omega)
    rw [← mul_sub]
    rw [wt,gain]
    refine mul_le_mul_of_nonneg_left (sub_le_sub ?_ le_rfl) ?_
    · exact pow_le_pow_left₀ (E.c_range _ _).1 hv _
    exact mul_nonneg (T_pos hk right_zero).le (F_pos hk right_zero).le
  simpa only [zero_mul,sub_zero] using gain_nn h hk right_zero

theorem total_gain (E : Experiment) :
    Euclid.total left.size right.size (gain E) =
      budgetH (C (diag E)) (Packet.prior E) - budgetH (C E) (Packet.prior E) := by
  simp only [Euclid.total,budgetH,← sum_sub_distrib]
  exact sum_congr rfl fun _ _ => sum_congr rfl fun _ _ => by unfold gain; ring

def funds (a : ℝ) := 19908512/10^8 - a

theorem net_bound (h : E.Calibrated) (hp : E.prior = U.data.ν) (ht : Correct E P)
    (hc : coarse P left right = true) (ha : a ≤ Coordinate.H E.warning) (i j : ℕ) :
    net i*C E i j^2 ≤ funds a + offset E i := by
  have he := sum_le_sum (s:=range left.size) fun k hk => row h (mem_range.mp hk) i j
  rw [sum_sub_distrib,← sum_mul,← Euclid.total,total_gain] at he
  have hu := approx ht.H (by norm_num) (of_decide_eq_true hc).2
  push_cast at hu
  rw [net,offset,funds]
  linarith only [he,hu,(abs_le.mp (H_error h hp)).1,ha]

end ThreeSat.Prior
