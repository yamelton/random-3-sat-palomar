module
public import ThreeSat.Curvature.Tangent
import all ThreeSat.Curvature.Tangent
@[expose] public section


/-! Exact rational tests for the maxima needed in the curvature
comparison. Cubing and squaring remove all fractional exponents. -/
open MeasureTheory Set Real Finset Filter ThreeSat.Stability ThreeSat.Info
open scoped ComplexConjugate NNReal Classical Topology
noncomputable section

namespace ThreeSat.Curvature

open ThreeSat.Tree ThreeSat.Thin ThreeSat.Extremum ThreeSat.Mellin

open ThreeSat.Polarized

open ThreeSat.Coordinate ThreeSat.Analytic
open Complex (I)

def peak (a b : ℕ) :=
  (a:ℝ)^a * (b:ℝ)^b / ((a:ℝ)+b)^(a+b)

theorem peak_max {a b : ℕ} (hb : 0 < b) {y : ℝ} (hy : y ∈ Icc (0:ℝ) 1) :
    y^a * (1-y)^b ≤ peak a b := by
  have hb' : (0:ℝ) < b := by exact_mod_cast hb
  by_cases ha : a = 0
  · subst a
    simp only [peak,Nat.cast_zero,zero_add,pow_zero,one_mul,div_self (pow_ne_zero b hb'.ne')]
    exact pow_le_one₀ (sub_nonneg.mpr hy.2) (sub_le_self _ hy.1)
  have ha' : (0:ℝ) < a := by exact_mod_cast Nat.pos_of_ne_zero ha
  have hn : 0 ≤ peak a b := by unfold peak; positivity
  rcases hy.1.eq_or_lt with h|h
  · simpa only [← h,zero_pow ha,zero_mul] using hn
  rcases hy.2.eq_or_lt with k|k
  · simpa only [k,sub_self,zero_pow hb.ne',mul_zero] using hn
  let r := y*((a:ℝ)+b)/a
  let t := (1-y)*((a:ℝ)+b)/b
  have hr : 0 < r := by unfold r; positivity
  have ht : 0 < t := by unfold t; have := sub_pos.mpr k; positivity
  have hh : r^a * t^b ≤ 1 := by
    rw [← Real.exp_log hr,← Real.exp_log ht,← Real.exp_nat_mul,← Real.exp_nat_mul,
      ← Real.exp_add,Real.exp_le_one_iff]
    have he := add_le_add (mul_le_mul_of_nonneg_left (Real.log_le_sub_one_of_pos hr) ha'.le)
      (mul_le_mul_of_nonneg_left (Real.log_le_sub_one_of_pos ht) hb'.le)
    refine he.trans_eq ?_
    unfold r t; field_simp; ring
  unfold peak
  rw [le_div_iff₀ (by positivity)]
  have he := mul_le_mul_of_nonneg_right hh (show 0 ≤ (a:ℝ)^a * (b:ℝ)^b by positivity)
  unfold r t at he
  rw [pow_add]
  simpa only [mul_pow,div_pow,one_mul,div_mul_eq_mul_div,mul_assoc,mul_left_comm,mul_comm]
    using (show y^a*(1-y)^b*(((a:ℝ)+b)^a*((a:ℝ)+b)^b) ≤ (a:ℝ)^a*(b:ℝ)^b by
      convert he using 1
      · rw [div_pow,div_pow,mul_pow,mul_pow]
        field_simp
      · ring)

def factor (n : ℕ) := ((n:ℝ)+2)*(n+1)
def Ratio (n : ℕ) (R : ℝ) :=
  0 ≤ R ∧ (3/2*factor n)^3 * peak (n*3) 4 ≤ R^3
def Tail (l : ℕ) (L : ℝ) :=
  0 ≤ L ∧ peak (l*2) 1 ≤ L^2

theorem Tail.bound {l : ℕ} {L p : ℝ} (h : Tail l L) (hp : p ∈ Ioc (0:ℝ) 1) :
    (1-p)^l ≤ L*√(p⁻¹) := by
  have he := (peak_max (a:=l*2) (b:=1) (by decide)
    (show 1-p ∈ Icc (0:ℝ) 1 from ⟨sub_nonneg.mpr hp.2,sub_le_self _ hp.1.le⟩)).trans h.2
  rw [sub_sub_cancel,pow_one,pow_mul] at he
  refine le_of_pow_le_pow_left₀ (n:=2) (by decide) (by have := h.1; positivity) ?_
  rw [mul_pow,Real.sq_sqrt (inv_nonneg.mpr hp.1.le),← div_eq_mul_inv]
  exact (le_div_iff₀ hp.1).mpr he

theorem Ratio.bound {n : ℕ} {R v : ℝ} (h : Ratio n R) (hv : v ∈ Ioo (0:ℝ) 1) :
    factor n*(1-v)^n ≤ R*ζ*(1-ζ)*3*v^(ζ-2) := by
  have he := peak_max (a:=n*3) (b:=4) (by decide)
    (show 1-v ∈ Icc (0:ℝ) 1 from ⟨sub_nonneg.mpr hv.2.le,sub_le_self _ hv.1.le⟩)
  rw [sub_sub_cancel,pow_mul] at he
  have hw : (3/2*factor n)*(1-v)^n*v^((4:ℝ)/3) ≤ R := by
    apply le_of_pow_le_pow_left₀ (n:=3) (by decide) h.1
    rw [mul_pow,mul_pow,← Real.rpow_mul_natCast hv.1.le,
      show (4:ℝ)/3 * (↑(3:ℕ):ℝ) = ↑(4:ℕ) by norm_num,Real.rpow_natCast,mul_assoc]
    exact (mul_le_mul_of_nonneg_left he (by unfold factor; positivity)).trans h.2
  rw [ζ,show (2:ℝ)/3-2= -(4/3:ℝ) by norm_num,Real.rpow_neg hv.1.le,← div_eq_mul_inv,
    le_div_iff₀ (Real.rpow_pos_of_pos hv.1 _)]
  linarith only [hw]

end ThreeSat.Curvature
