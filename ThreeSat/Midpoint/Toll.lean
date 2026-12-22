module
public import CertifiedDecision
public import ThreeSat.Midpoint.Sets
import all ThreeSat.Midpoint.Sets
public meta import ThreeSat.Midpoint.Sets
@[expose] public section

open Set Filter Finset Real Metric
open scoped Classical Topology
noncomputable section

namespace ThreeSat.Midpoint

open ThreeSat.Stencil ThreeSat.Enclosure ThreeSat.Packet ThreeSat.Linear
open scoped ComplexConjugate
set_option exponentiation.threshold 1024

open MeasureTheory ThreeSat.Info ThreeSat.Tree ThreeSat.Mellin ThreeSat.Thin ThreeSat.Coordinate
open scoped NNReal

open ThreeSat.Radar ThreeSat.Analytic ThreeSat.Spectrum ThreeSat.Weights


open ThreeSat.Mesh


theorem toll14 : toll width 14 ≤ 3/10^16 := by
  have he : exp (-2*π*(14*width)) ≤ 12/10^18 := by
    rw [neg_mul,neg_mul,Real.exp_neg,← one_div,div_le_div_iff₀ (Real.exp_pos _) (by positivity)]
    have hh : exp 39 ≤ exp (2*π*(14*width)) :=
      Real.exp_le_exp.mpr (by unfold width; linarith [Real.pi_gt_d2])
    rw [show (39:ℝ)=↑(39:ℕ)*1 by norm_num,Real.exp_nat_mul] at hh
    have hu : (2718/1000:ℝ)^39 ≤ exp (2*π*(14*width)) :=
      (pow_le_pow_left₀ (by norm_num) (by linarith only [Real.exp_one_gt_d9] :
        2718/1000 ≤ exp 1) _).trans hh
    norm_num at hu
    linarith only [hu]
  unfold toll Mesh.drop
  rw [← div_eq_inv_mul,mul_div_assoc',div_le_iff₀ (by linarith only [he] :
    0 < 1-exp (-2*π*(14*width)))]
  linarith only [he]

def massQ (j : ℕ) := (1/2:ℚ)^(j+1)
def rateQ : ℕ → ℚ
  | 0 => 4
  | 1 => 1
  | j+2 => 1 / (((j:ℚ)+1)*(j+2))

def capQ (j : ℕ) := (if j=1 then 85 else 27)*rateQ j*massQ (Mesh.mode j)

theorem mass_cast (j : ℕ) : (massQ j:ℝ) = Mesh.mass j := by simp [massQ,Mesh.mass]
theorem rate_cast (j : ℕ) : (rateQ j:ℝ) = Mesh.scale j := by
  match j with
  | 0 | 1 | _+2 => simp [rateQ,Mesh.scale]
theorem cap_cast (j : ℕ) : (capQ j:ℝ) = rowCap j * Mesh.mass (Mesh.mode j) := by
  by_cases hj : j = 1 <;> simp [capQ,rate_cast,mass_cast,rowCap,hj]


theorem capQ_bound : (∑ j ∈ range 48, capQ j) + 340*(1-∑ j ∈ range 48, massQ j)
    ≤ (83535026125:ℚ)/10^9 := by record_decision

set_option maxHeartbeats 600000 in
theorem cap_upper_of {n : ℕ} (ht : (∑ j ∈ range n, capQ j) + 340*(1-∑ j ∈ range n, massQ j)
    ≤ (83535026125:ℚ)/10^9) : capMass ≤ 83535026125/10^9 := by
  have he (j : ℕ) : rowCap j*Mesh.mass (Mesh.mode j) ≤ 340*Mesh.mass j := by
    rw [rowCap,mul_assoc]
    have hw := mul_le_mul_of_nonneg_right
      (show (if j=1 then 85 else 27:ℝ) ≤ 85 by split <;> norm_num) (outer_pos j).le
    exact hw.trans ((mul_le_mul_of_nonneg_left (outer_bound j) (by norm_num : (0:ℝ)≤85)).trans_eq
      (by ring))
  have hu := hasSum_le (hf := (hasSum_nat_add_iff' n).mpr cap_sum)
    (hg := ((hasSum_nat_add_iff' n).mpr mass_series).mul_left 340) (fun i => he (i+n))
  have hh := (Rat.cast_le (K:=ℝ)).mpr ht
  simp only [Rat.cast_add,Rat.cast_sub,Rat.cast_mul,Rat.cast_div,Rat.cast_pow,Rat.cast_one,
    Rat.cast_ofNat,Rat.cast_sum,cap_cast,mass_cast] at hh
  exact (sub_le_iff_le_add'.mp hu).trans hh

theorem cap_upper : capMass ≤ 83535026125/10^9 := cap_upper_of capQ_bound

theorem cap_partial {G : Densities} (hg : Canonical G) (X : Finset Key) :
    ∑ i ∈ X, capS 14 rowCap i ≤ 100 := by
  refine (partial_excess hg width_pos le_rfl (by norm_num : (0:ℝ)<14)
    rowCap_nn cap_sum X).trans ?_
  have h := toll_nn width_pos (by norm_num : (0:ℝ)<14)
  calc
    _ ≤ 83535026125/10^9*(1+3/10^16:ℝ) := by gcongr <;> first | exact cap_upper | exact toll14
    _ ≤ _ := by norm_num

end ThreeSat.Midpoint
