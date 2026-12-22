module
public import ThreeSat.Bands.Test
import all ThreeSat.Bands.Test
@[expose] public section


/-! A lower grid bound for the complementary quadratic form.
Both truncations are by positivity, so there is no tail penalty. -/
open MeasureTheory Set Real Finset Filter ThreeSat.Stability ThreeSat.Info
open scoped ComplexConjugate NNReal Classical Topology
noncomputable section

namespace ThreeSat.Bands

open ThreeSat.Tree ThreeSat.Thin ThreeSat.Extremum ThreeSat.Mellin

open ThreeSat.Binomial ThreeSat.Split ThreeSat.Analytic ThreeSat.Spectrum

open ThreeSat.Mesh 
open Complex (I)

def totL (T : Design) (y : Vector) (N : ℝ) :=
  budget T y (fun i => cL i * (1+toll width N*cR i))
def error (T : Design) (y : Vector) (N : ℝ) :=
  toll width N * (totR T y + totL T y N)

variable {A : Densities} {N : ℝ} (ha : Canonical A) (hn : 0 < N)
    {T : Design} (ht : T.τ ≤ 1/2) {E D : Experiment} {r : ℝ≥0}
    (h : Match E D r) (hc : E.Calibrated) (hd : D.Calibrated) (y : Vector)

include ha hn
theorem rear_cost (U : Finset Pick) :
    ∑ i ∈ U, Mesh.t A N i * bL T y (rowT N i) ≤ totL T y N := by
  simp only [bL,totL,budget,mul_sum]
  rw [sum_comm]
  refine sum_le_sum fun m _ => ?_
  have hp : 0 ≤ cL m := by unfold cL; have := (weight_pos m.1); positivity
  have he := mul_le_mul_of_nonneg_left (rear_samples ha hn m.2 U)
    (show 0 ≤ 200000000*(T.S.card:ℝ)*cL m*T.amps y m^2 by positivity)
  rw [mul_sum] at he
  refine le_trans (le_of_eq ?_) (he.trans_eq ?_)
  · exact sum_congr rfl fun _ _ => by ring
  unfold cR; ring

include ht h hc hd
theorem integrate_rows (U : Finset Pick) :
    ∑ k ∈ U, Mesh.t A N k * (∫ s, part T E D r y (s,rowT N k) ∂(topBand A).law) ≤
      (∫ z, part T E D r y z ∂(frame A).law) + toll width N*totR T y := by
  have hi := part_int T (frame A) hc hd r y
  have hl := Mean.finite_sum U (fun k _ =>
    (Mean.of_int (col_int T y (frame A) hc hd r (rowT N k))).scale (Mesh.t A N k))
  have hr := (Mean.of_int hi.integral_prod_left).add ((integrated T y (frame A)).scale (toll width N))
  rw [Mellin.Frame.law,integral_prod _ hi]
  refine (le_of_eq hl.eq.symm).trans ((integral_mono_ae hl.integrable hr.integrable ?_).trans_eq hr.eq)
  filter_upwards [hi.prod_right_ae] with s hs
  exact row_rule ha hn ht h hc hd y hs U

set_option maxHeartbeats 600000 in
theorem lower (S U : Finset Pick) :
    kept A N (part T E D r y) S U ≤
      (∫ z, T.kernel E D r y z ∂(frame A).law) + error T y N := by
  have he (k : Pick) := mul_le_mul_of_nonneg_left (col_rule ha hn ht h hc hd y (rowT N k) S)
    (t_nn N hn A k)
  simp only [mul_add,mul_sum] at he
  have hw := sum_le_sum (s:=U) fun k _ => he k
  rw [sum_add_distrib] at hw
  rw [kept,sum_comm]
  apply le_trans (le_of_eq ?_) (hw.trans ?_)
  · exact sum_congr rfl fun _ _ => sum_congr rfl fun _ _ => by ring
  have hu := integrate_rows ha hn ht h hc hd y U
  have hv := integral_mono (part_int T (frame A) hc hd r y) (T.kernel_i (frame A) hc hd r y)
    (fun z => (part_between T hc hd r y z).2)
  have hl := mul_le_mul_of_nonneg_left (rear_cost (T:=T) ha hn y U)
    (toll_nn width_pos hn)
  have hm : ∑ k ∈ U, Mesh.t A N k * (toll width N * bL T y (rowT N k)) =
      toll width N * ∑ k ∈ U, Mesh.t A N k * bL T y (rowT N k) := by
    rw [mul_sum]; exact sum_congr rfl fun _ _ => by ring
  rw [hm,error]
  linarith only [hu,hv,hl]
end ThreeSat.Bands
