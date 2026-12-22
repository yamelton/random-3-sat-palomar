module
public import CertifiedDecision
public import ThreeSat.Coordinate.Height
import all ThreeSat.Coordinate.Height
public meta import ThreeSat.Coordinate.Height
@[expose] public section


/-! A sharper inverse bound from the first 52 moment estimates. -/
open MeasureTheory Set Real Finset Filter ThreeSat.Stability ThreeSat.Info
open scoped ComplexConjugate NNReal Classical Topology
noncomputable section

namespace ThreeSat.Coordinate

open ThreeSat.Tree ThreeSat.Thin ThreeSat.Extremum ThreeSat.Mellin

open ThreeSat.Polarized

variable {E D : Experiment} {P : Process}

theorem inv_same (hp : E.prior = D.prior) : inv E = inv D := by
  refine (inv_sum E).unique ?_
  exact (inv_sum D).congr_fun fun i => by rw [Experiment.b,Experiment.b,hp]

theorem inv_diag (E : Experiment) : inv (Blind.diag E) = inv E :=
  inv_same (Blind.diag_prior _)

theorem inv_cap [P.data.Bounds] (hp : E.prior = P.data.ν) : inv E.warning ≤ 142/100 := by
  have ha := inv_sum' E 52
  have hb := inv_sum' E.warning 52
  simp only [Experiment.warning,Experiment.power_b] at hb
  have hs : inv E.warning - ∑ i ∈ range 52, E.b i^2 ≤
      (hi 52:ℝ)*(inv E-∑ i ∈ range 52, E.b i) := by
    refine hasSum_le (fun i => ?_) hb (ha.mul_left _)
    rw [sq]
    exact mul_le_mul_of_nonneg_right ((moment_anti E.prior (Nat.le_add_left 52 i)).trans
      (moment_high hp 52 (by decide) (by decide))) (moment_nonneg _ _)
  have hc : ∑ i ∈ range 52, E.b i^2 ≤ 1 + ∑ j ∈ range 51, (hi (j+1):ℝ)^2 := by
    rw [show 52=51+1 by rfl,sum_range_succ',b_zero,one_pow,add_comm]
    apply add_le_add_right
    refine sum_le_sum fun j hj => ?_
    have := mem_range.mp hj
    exact pow_le_pow_left₀ (show 0 ≤ E.b (j+1) from moment_nonneg _ _)
      (moment_high hp (j+1) (by omega) (by omega)) 2
  have ht : 1 + ∑ j ∈ range 51, (hi (j+1):ℝ)^2 ≤ 1389/1000 := by
    have hh : 1 + ∑ j ∈ range 51, hi (j+1)^2 ≤ 1389/1000 := by record_decision
    simpa using (Rat.cast_le (K:=ℝ)).mpr hh
  have hw : (hi 52:ℝ) ≤ 83/10000 := by norm_num [hi,panel]
  have he : 1 ≤ ∑ i ∈ range 52, E.b i := by
    simpa [b_zero] using (sum_le_sum_of_subset_of_nonneg (f:=E.b)
      (range_mono (by decide : 1 ≤ 52)) (fun i _ _ => (moment_nonneg _ _ : 0 ≤ E.b i)))
  have hn := ha.nonneg fun i => moment_nonneg _ _
  linarith only [hs,hc,ht,inverse hp,he,mul_le_mul_of_nonneg_right hw hn]

end ThreeSat.Coordinate
