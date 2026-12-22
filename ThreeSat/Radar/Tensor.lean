module
public import ThreeSat.Radar.Fields
import all ThreeSat.Radar.Fields
public import ThreeSat.Radar.Operator
import all ThreeSat.Radar.Operator
public import ThreeSat.Radar.Fuel
import all ThreeSat.Radar.Fuel
public import ThreeSat.Euclid.Mean
import all ThreeSat.Euclid.Mean
@[expose] public section


/-! From two scalar arguments to a two-dimensional array. -/
open Set Filter Finset Real Metric
open scoped Classical Topology
noncomputable section

namespace ThreeSat.Radar

open ThreeSat.Stencil ThreeSat.Enclosure ThreeSat.Packet ThreeSat.Linear
open scoped ComplexConjugate
set_option exponentiation.threshold 1024

open MeasureTheory ThreeSat.Info ThreeSat.Tree ThreeSat.Mellin ThreeSat.Thin ThreeSat.Coordinate
open scoped NNReal

open ThreeSat.Euclid (Cap)

structure Valid (a : Bool) (A : Chart) : Prop where
  shape : ready (nodes a).size A = true
  check : run a (nodes a) A = true
  op : Limited A (nodes a).size (slope a)
  small : a = false → ∑ i ∈ range A.size, eta (beam A i)^2 ≤ 2

theorem sum_s : ∑ i ∈ range left.size, Packet.s left i^2 ≤ 2 := by
  simp only [Packet.s,div_pow,← sum_div]
  rw [div_le_iff₀ (pow_pos prec_pos' 2)]
  have he := alpha_sum
  rw [total_eq] at he
  exact_mod_cast he

theorem sum_eta : ∑ i ∈ range rearData.size, eta (beam rearData i)^2 ≤ 2 := by
  simp only [eta,div_pow,← sum_div]
  rw [div_le_iff₀ (pow_pos W_pos 2)]
  have he := beta_sum
  rw [total_eq] at he
  exact_mod_cast he

variable {A B : Chart}

theorem left_norm (h : Valid true A) (p : Point) :
    ∑ i ∈ range A.size, ‖model true left (beam A i) (X p)‖^2 ≤ (3/2:ℝ)^2 := by
  have he : len left.size (fun i => input true left i (X p)) ≤ 2 := by
    unfold len
    apply le_trans _ sum_s
    refine sum_le_sum (fun i _ => ?_)
    have hh := Xr p
    have ha := pow_le_one₀ (n:=deg left i) hh.1 hh.2
    have hb := pow_nonneg hh.1 (deg left i)
    have hc : |Packet.base true (deg left i) (X p)| ≤ 1 := by
      rw [Packet.base,if_pos rfl,abs_le]
      constructor <;> linarith only [hh.1,hh.2,ha,hb]
    change input true left i (X p) ^ 2 ≤ s left i ^ 2
    rw [input,mul_pow,← sq_abs (Packet.base _ _ _)]
    exact mul_le_of_le_one_right (sq_nonneg _) (pow_le_one₀ (abs_nonneg _) hc)
  have hu : Limited A left.size (1026/1000) := by
    simpa [nodes,slope,ceiling] using h.op
  exact (hu (fun i => input true left i (X p))).trans
    ((mul_le_mul_of_nonneg_left he (by norm_num)).trans (by norm_num))

theorem right_norm (h : Valid false B) (p : Point) :
    ∑ i ∈ range B.size, ‖atT (beam B i) (x p)‖^2 ≤ (3/2*xGap p)^2 := by
  have hw (i : ℕ) :
      ‖atT (beam B i) (x p)‖^2 ≤ eta (beam B i)^2 * xGap p := by
    rw [atT,norm_mul,Complex.norm_real,Real.norm_eq_abs,mul_pow,sq_abs]
    exact mul_le_mul_of_nonneg_left (rear_sq (pre_ok p) _) (sq_nonneg _)
  apply (sum_le_sum (fun i _ => hw i)).trans
  rw [← sum_mul]
  have hg : 1 ≤ xGap p := (one_le_inv₀ (xp p)).mpr (sub_le_self 1 (xr p).1)
  exact (mul_le_mul_of_nonneg_right (h.small rfl) (xg p).le).trans (by nlinarith only [hg])

def tolerance (p : Point) := 9/10^9*xGap p + 5/10^10*xGap p^2

def residual (A B : Chart) (p : Point) (i j : ℕ) :=
  (model true left (beam A i) (X p) * model false right (beam B j) (x p)).re -
  (atS (beam A i) (X p)*atT (beam B j) (x p)).re

theorem pointwise (ha : Valid true A) (hb : Valid false B) (p : Point) :
    Cap A.size B.size (residual A B p) (tolerance p) := by
  have hh := Euclid.tensor (u:=fun i => model true left (beam A i) (X p) - atS (beam A i) (X p))
    (v:=fun j => atT (beam B j) (x p))
    (by norm_num : (0:ℝ) ≤ 6/10^9) (by have := xg p; positivity : 0 ≤ 3/2*xGap p)
    (left_all ha.shape ha.check (Xr p)) (right_norm hb p)
  have hv := Euclid.tensor (u:=fun i => model true left (beam A i) (X p))
    (v:=fun j => model false right (beam B j) (x p) - atT (beam B j) (x p))
    (by norm_num : (0:ℝ) ≤ 3/2) (by positivity : 0 ≤ 3/10^10*xGap p^2)
    (left_norm ha p) (right_all hb.shape hb.check (xr p))
  refine ((hh.add hv).mono (b:=tolerance p) ?_).dominate (fun i _ j _ => ?_)
  · unfold tolerance; linarith only [sq_nonneg (xGap p)]
  · simp only [residual,sub_mul,mul_sub,Complex.sub_re]
    apply le_of_eq; congr 1; ring

end ThreeSat.Radar
