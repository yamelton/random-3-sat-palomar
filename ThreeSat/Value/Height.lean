module
public import ThreeSat.Value.Total
import all ThreeSat.Value.Total
@[expose] public section

open Set Filter Finset Real Metric
open scoped Classical Topology
noncomputable section

namespace ThreeSat.Value

open ThreeSat.Enclosure ThreeSat.Packet ThreeSat.Linear
open scoped ComplexConjugate
set_option exponentiation.threshold 1024

open MeasureTheory ThreeSat.Info ThreeSat.Tree ThreeSat.Mellin ThreeSat.Thin ThreeSat.Coordinate
open scoped NNReal

open ThreeSat.Radar ThreeSat.Analytic ThreeSat.Spectrum 

open ThreeSat.Mesh

open ThreeSat.Tint hiding Chart

open ThreeSat.Euclid (Cap)

open ThreeSat.Blind
open ThreeSat.Cascade (Band)


def Hd' : ℝ := 16/10^10
def tipped (b : Band) (x : ℝ) := b.shift*x+b.θ*x^2/4
def extremes (b : Band) (x : ℝ) :=
  max (tipped b (b.low-Hd'-x)) (tipped b (b.high+Hd'-x))

theorem Hd_ok : Holds Hd Hd' := by
  simpa only [Hd,Hd',Int.cast_ofNat,Int.cast_pow] using
    rat 16 (show (0:ℤ)<10^10 by decide)

theorem one_ok (b : Band) {v : Box} {x : ℝ} (h : Holds v x) :
    Holds (one b v) (tipped b x) := by
  have he := ((angle_ok b).mul (h.pow 2)).div (show (0:ℤ)<4 by decide)
  rw [Int.cast_ofNat] at he
  exact ((tilt_ok b).mul h).add he

theorem both_ok (b : Band) {v : Box} {x : ℝ} (h : Holds v x) :
    Holds (both b v) (extremes b x) :=
  larger_ok (one_ok _ (((Limit.atH_ok b.h0).sub Hd_ok).sub h))
    (one_ok _ (((Limit.atH_ok b.h1).add Hd_ok).sub h))

theorem angle_eq (E : Experiment) (G : Limit.Grid) :
    -angleD E G = budgetH (C E) (Packet.prior E) - height E G := by
  simp only [angleD,Euclid.dot,Euclid.total,u,zw,budgetH,height,
    ← sum_sub_distrib,← Finset.sum_neg_distrib]
  exact sum_congr rfl fun i _ => sum_congr rfl fun j _ => by ring

theorem extreme_bound {b : Band} (h : Cascade.Config b) {l r x : ℝ}
    (hl : l ≤ x) (hr : x ≤ r) :
    tipped b x ≤ max (tipped b l) (tipped b r) := by
  rcases le_total (b.shift+b.θ*x/2) 0 with he|he
  · apply le_max_of_le_left
    unfold tipped
    linarith only [mul_nonpos_of_nonpos_of_nonneg he (sub_nonneg.mpr hl),
      mul_nonneg h.theta.le (sq_nonneg (x-l))]
  apply le_max_of_le_right
  unfold tipped
  linarith only [mul_nonneg he (sub_nonneg.mpr hr),mul_nonneg h.theta.le (sq_nonneg (r-x))]

theorem angle_bound {b : Band} (h : Cascade.Config b) {E : Experiment} {J : Process}
    (a : E.Calibrated) (v : E.prior = J.data.ν)
    (hi : Coordinate.H E.warning ∈ Icc b.low b.high) (G : Limit.Grid) :
    b.θ*angleD E G^2/4 - b.shift*angleD E G ≤ extremes b (height E G) := by
  have he : |budgetH (C E) (Packet.prior E) - Coordinate.H E.warning| ≤ Hd' :=
    H_error a v
  rw [show b.θ*angleD E G^2/4 - b.shift*angleD E G = tipped b (-angleD E G) by
    unfold tipped; ring,angle_eq]
  exact extreme_bound h (by linarith only [(abs_le.mp he).1,hi.1])
    (by linarith only [(abs_le.mp he).2,hi.2])

end ThreeSat.Value

