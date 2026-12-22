module
public import SatValue
import all SatValue
public import ThreeSat.Limit.Full
import all ThreeSat.Limit.Full
public import ThreeSat.Slope.Sample
import all ThreeSat.Slope.Sample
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


def u (E : Experiment) (G : Limit.Grid) := zw (C E) (Limit.center G)
def d (E : Experiment) (G : Limit.Grid) (i j : ℕ) :=
  u E G i j / Limit.sizeD G i j
def normD (E : Experiment) (G : Limit.Grid) :=
  Euclid.radius left.size right.size (d E G)
def direction (H : Experiment) (G : Limit.Grid) (i j : ℕ) :=
  T i j * (C H i j - Limit.center G i j)
def valueCost (H : Experiment) (G : Limit.Grid) := Packet.cost (Limit.center G) (C H)

theorem scalar_cost {c x b l t : ℝ} (hl : 0 < l)
    (h : Curvature.cover 1 (l^2) x c) :
    t^2 * price b x - t*(b-x)*(t*(c^2-x^2)) + (1/4)*(t*(c^2-x^2)/l)^2 ≤
      t^2 * price b c := by
  rw [div_pow]
  unfold Curvature.cover at h
  unfold price
  apply le_of_mul_le_mul_right _ (sq_pos_of_pos hl)
  rw [add_mul,mul_assoc (1/4:ℝ),div_mul_cancel₀ _ (pow_ne_zero _ hl.ne')]
  linarith only [mul_le_mul_of_nonneg_left h (sq_nonneg (t*(c-x)))]

variable {E H : Experiment} {G : Limit.Grid} {i j : ℕ}

theorem cost_bound (w : Limit.Good E G) (H : Experiment) :
    valueCost H G - Euclid.dot left.size right.size (direction H G) (u E G) +
      normD E G ^ 2 /4 ≤ Packet.cost (C E) (C H) := by
  have he : Euclid.total left.size right.size (fun i j =>
      Packet.W i j * price (C H i j) (Limit.center G i j) -
      direction H G i j*u E G i j+(1/4)*d E G i j^2) ≤ Packet.cost (C E) (C H) := by
    refine Euclid.mono ?_
    intro i hi j hj
    obtain ⟨_,hl,_,hc⟩ := w.at hi hj
    rw [← Prior.square_T]
    exact scalar_cost hl hc
  rw [Euclid.add,Euclid.sub,Euclid.mul] at he
  rw [normD,Euclid.rsq,div_eq_inv_mul,← one_div]
  exact he

theorem unit_d (w : Limit.Good E G) (hi : i < left.size) (hj : j < right.size) :
    Limit.sizeD G i j*d E G i j = u E G i j :=
  mul_div_cancel₀ _ (w.at hi hj).2.1.ne'

theorem u_norm (w : Limit.Good E G) :
    Cap left.size right.size (u E G) (68/100*normD E G) := by
  refine ((Euclid.rad _ _ (d E G)).scale (show (0:ℝ) ≤ 68/100 by norm_num)).dominate ?_
  intro i hi j hj
  rw [← unit_d w hi hj,abs_mul,abs_mul,abs_of_pos (w.at hi hj).2.1,
    abs_of_pos (show (0:ℝ) < 68/100 by norm_num)]
  exact mul_le_mul_of_nonneg_right (w.at hi hj).2.2.1 (abs_nonneg _)

theorem u_image (w : Limit.Good E G) {A B : Chart} (a : Valid true A) (b : Valid false B)
    {r s : ℕ} (hr : r ≤ A.size) (hs : s ≤ B.size) :
    Cap r s (U A B (u E G)) (102/100*normD E G) :=
  ((U_bound a b (u_norm w)).limit hr hs).mono (by linarith)

end ThreeSat.Value

