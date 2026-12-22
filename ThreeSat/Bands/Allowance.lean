module
public import ThreeSat.Bands.Tensor
import all ThreeSat.Bands.Tensor
@[expose] public section


/-! A rational allowance for all the sampling errors, independent
of the retained frequencies. -/
open MeasureTheory Set Real Finset Filter ThreeSat.Stability ThreeSat.Info
open scoped ComplexConjugate NNReal Classical Topology
noncomputable section

namespace ThreeSat.Bands

open ThreeSat.Tree ThreeSat.Thin ThreeSat.Extremum ThreeSat.Mellin

open ThreeSat.Binomial ThreeSat.Split ThreeSat.Analytic ThreeSat.Spectrum

open ThreeSat.Mesh 
open Complex (I)

theorem small_toll : toll width 20 ≤ 2/10^23 := by
  have he : exp (-2*π*(20*width)) ≤ 5/10^25 := by
    rw [neg_mul,neg_mul,Real.exp_neg,← one_div,div_le_div_iff₀ (Real.exp_pos _) (by positivity)]
    have hh : exp 56 ≤ exp (2*π*(20*width)) :=
      Real.exp_le_exp.mpr (by unfold width; linarith [Real.pi_gt_three,Real.pi_gt_d2])
    rw [show (56:ℝ)=↑(56:ℕ)*1 by norm_num,Real.exp_nat_mul] at hh
    have hu : (2718/1000:ℝ)^56 ≤ exp (2*π*(20*width)) :=
      (pow_le_pow_left₀ (by norm_num) (by linarith only [Real.exp_one_gt_d9] :
        2718/1000 ≤ exp 1) _).trans hh
    norm_num at hu
    linarith only [hu]
  unfold toll Mesh.drop
  rw [← div_eq_inv_mul,mul_div_assoc',div_le_iff₀ (by linarith only [he] :
    0 < 1-exp (-2*π*(20*width)))]
  linarith only [he]

structure Size (T : Design) : Prop where
  tau : T.τ ≤ 1/2
  count : T.S.card ≤ 600
  orders : ∀ i ∈ T.S, i.1 < 100 ∧ i.2 < 40

variable {T : Design} (ht : Size T) (y : Vector)
include ht

theorem cost_bound (i : Index) (hi : i ∈ T.S) :
    toll width 20 * (200000000 * (T.S.card:ℝ) *
      (Info.weight i.1 * cR i + cL i * (1+toll width 20*cR i))) ≤
      (1/100000)*Info.weight i.1 := by
  obtain ⟨hl,hr⟩ := ht.orders i hi
  have hw : (i.1:ℝ)+1 ≤ 100 := by exact_mod_cast hl
  have hu : (i.2:ℝ)+1 ≤ 40 := by exact_mod_cast hr
  have hx : (T.S.card:ℝ) ≤ 600 := by exact_mod_cast ht.count
  have hp := toll_nn width_pos (by norm_num : (0:ℝ)<20)
  have hc : 0 ≤ cR i := sq_nonneg _
  have hn : cR i ≤ 1600 := (pow_le_pow_left₀ (by positivity) hu 2).trans_eq (by norm_num)
  have he : toll width 20 * (200000000 * (T.S.card:ℝ) *
      (cR i + 96*((i.1:ℝ)+1)^2 * (1+toll width 20*cR i))) ≤ 1/100000 := by
    calc
      _ ≤ 2/10^23 * (200000000 * (600:ℝ) *
          (1600+96*100^2*(1+2/10^23*1600))) := by gcongr <;> exact small_toll
      _ ≤ _ := by norm_num
  have hx := mul_le_mul_of_nonneg_right he (Info.weight_pos i.1).le
  unfold cL
  linarith only [hx]

theorem error_bound :
    error T y 20 ≤ (1/100000)*dot T.S (T.amps y) (T.amps y) := by
  simp only [error,totR,totL,budget,Split.dot,mul_sum,← sum_add_distrib]
  refine sum_le_sum fun i hi => ?_
  linarith only [mul_le_mul_of_nonneg_right (cost_bound ht i hi) (sq_nonneg (T.amps y i))]

omit ht in
def Passed (T : Design) (A : Densities) (E D : Experiment) (r : ℝ≥0)
    (S U : Finset Pick) : Prop :=
  ∀ y, (T.cap+1/100000)*dot T.S (T.amps y) (T.amps y) ≤ ∑ i ∈ T.S, y i ^ 2 +
    kept A 20 (part T E D r y) S U

theorem positive {E D : Experiment} {r : ℝ≥0} {A : Densities} {S U : Finset Pick}
    (ha : Canonical A) (h : Match E D r) (hc : E.Calibrated) (hd : D.Calibrated)
    (hp : Passed T A E D r S U) :
    T.Positive (frame A) E D r := by
  intro v
  have he := lower ha (by norm_num : (0:ℝ) < 20) ht.tau h hc hd v S U
  linarith only [hp v,he,error_bound ht v]
end ThreeSat.Bands
