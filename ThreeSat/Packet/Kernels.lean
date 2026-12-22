module
public import ThreeSat.Packet.Domain
import all ThreeSat.Packet.Domain
public import ThreeSat.Coordinate.Height
import all ThreeSat.Coordinate.Height
@[expose] public section


/-! Continuum estimates used by all moment comparisons. -/
open Set Filter Finset Real Metric
open scoped Classical Topology
noncomputable section

namespace ThreeSat.Packet

open ThreeSat.Stencil ThreeSat.Enclosure
open scoped ComplexConjugate
set_option exponentiation.threshold 1024

open MeasureTheory ThreeSat.Info ThreeSat.Coordinate ThreeSat.Tree ThreeSat.Mellin
open scoped NNReal

def frontTarget (b : Bool) (y : ℝ) :=
  if b then benefit (1-y) else ent y

def rearTarget (b : Bool) (p : ℝ) :=
  if b then √((1-p)⁻¹) else (1-p)⁻¹

def depth (b : Bool) : ℕ := if b then 2 else 3

theorem front_ok (b : Bool) {y : ℝ} (hy : y ∈ Icc (0:ℝ) 1) :
    |-rule true left b y - frontTarget b y| ≤ Packet.fee true b := by
  rcases hy.2.eq_or_lt with h|h
  · subst y
    cases b <;> norm_num [rule,base,frontTarget,benefit,ent,ζ,Real.zero_rpow,Packet.fee]
  have hp := sub_pos.mpr h
  have hh := left_ok b (neg_nonneg.mpr (Real.log_nonpos hp.le (sub_le_self 1 hy.1)))
  simp only [deviation,factor,if_true,one_mul,neg_neg,Real.exp_log hp,sub_sub_cancel] at hh
  rw [← abs_neg,neg_sub,sub_neg_eq_add,add_comm]
  cases b
  · simpa only [frontTarget,desired,if_true,Bool.false_eq_true,if_false,neg_neg,Real.exp_log hp,
      ent,neg_mul,sub_neg_eq_add,mul_comm (Real.log (1-y))] using! hh
  · simp only [frontTarget,benefit,ζ,if_true,Real.rpow_def_of_pos hp]
    simp only [desired,if_true,neg_neg,Real.exp_log hp] at hh
    convert! hh using 2; ring

theorem root_exp {p : ℝ} (hp : 0 < 1-p) :
    (1-p)*(1-p)*√((1-p)⁻¹) = exp (log (1-p)*(3/2)) := by
  rw [Real.sqrt_eq_rpow,Real.rpow_def_of_pos (inv_pos.mpr hp),Real.log_inv]
  conv_lhs =>
    lhs
    rw [← Real.exp_log hp]
  rw [← exp_add,← exp_add]
  congr 1; ring

theorem rear_ok (b : Bool) {p : ℝ} (hp : p ∈ Ico (0:ℝ) 1) :
    |rule false right b p - rearTarget b p| ≤ Packet.fee false b * (1-p)⁻¹^depth b := by
  have hv := sub_pos.mpr hp.2
  have hh := right_ok b (neg_nonneg.mpr (Real.log_nonpos hv.le (sub_le_self 1 hp.1)))
  simp only [deviation,factor,mode,desired,Bool.false_eq_true,if_false,neg_neg,Real.exp_log hv,
    sub_sub_cancel] at hh
  rw [inv_pow,← div_eq_mul_inv,le_div_iff₀ (pow_pos hv _),← abs_of_pos (pow_pos hv (depth b)),
    ← abs_mul]
  cases b
  · simp only [Bool.false_eq_true,if_false] at hh
    simp only [rearTarget,depth,Bool.false_eq_true,if_false]
    convert! hh using 2
    field_simp
  · simp only [if_true] at hh
    simp only [rearTarget,depth,if_true]
    rw [← root_exp hv] at hh
    convert! hh using 2; ring

def allowance (b : Bool) : ℝ := if b then 7/10^11 else 6/10^12

theorem rear_range (b : Bool) (p : Point) :
    rearTarget b (x p) ∈ Icc (0:ℝ) (xGap p^depth b) := by
  have hu : 1 ≤ xGap p := (one_le_inv₀ (xp p)).mpr (sub_le_self 1 (xr p).1)
  have he : xGap p ≤ xGap p ^ depth b := by
    simpa using pow_le_pow_right₀ hu (show 1 ≤ depth b by cases b <;> decide)
  cases b
  · exact ⟨(xg _).le,he⟩
  · exact ⟨Real.sqrt_nonneg _,(root_le p).trans he⟩

theorem front_range (b : Bool) (p : Point) :
    frontTarget b (X p) ∈ Icc (0:ℝ) (if b then 3 else 1) := by
  cases b
  · exact ent_bounds (Xr _)
  · exact benefit_mem ⟨sub_nonneg.mpr (Xr p).2,sub_le_self 1 (Xr p).1⟩

def sample (b : Bool) (p : Point) :=
  -rule true left b (X p) * rule false right b (x p)
def pointValue (b : Bool) (p : Point) :=
  frontTarget b (X p)*rearTarget b (x p)

theorem product_ok (b : Bool) (p : Point) :
    |sample b p - pointValue b p| ≤ allowance b * xGap p^depth b := by
  let A := -rule true left b (X p)
  let Y := rule false right b (x p)
  let P := frontTarget b (X p)
  let Q := rearTarget b (x p)
  have hp := front_range b p
  have hq := rear_range b p
  have ha : |A-P| ≤ Packet.fee true b := front_ok b (Xr p)
  have hy : |Y-Q| ≤ Packet.fee false b * xGap p^depth b := rear_ok b (xr p)
  have hv : |A| ≤ (if b then 3 else 1) + Packet.fee true b := by
    rw [← sub_add_cancel A P,add_comm _ P]
    exact (abs_add_le ..).trans (add_le_add (by rw [abs_of_nonneg hp.1]; exact hp.2) ha)
  have hn := mul_le_mul hv hy (abs_nonneg _) ((abs_nonneg _).trans hv)
  have hk := mul_le_mul ha (show |Q| ≤ xGap p^depth b by rw [abs_of_nonneg hq.1]; exact hq.2)
    (abs_nonneg _) ((abs_nonneg _).trans ha)
  change |A*Y-P*Q| ≤ _
  rw [show A*Y-P*Q = A*(Y-Q)+(A-P)*Q by ring]
  apply (abs_add_le _ _).trans
  rw [abs_mul,abs_mul]
  apply (add_le_add hn hk).trans
  rw [← mul_assoc,← add_mul]
  exact mul_le_mul_of_nonneg_right (by cases b <;> norm_num [allowance,Packet.fee])
    (pow_nonneg (xg p).le _)

end ThreeSat.Packet
