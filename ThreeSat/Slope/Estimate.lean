module
public import ThreeSat.Slope.Totals
import all ThreeSat.Slope.Totals
public import ThreeSat.Roll.Defect
import all ThreeSat.Roll.Defect
@[expose] public section

open Set Filter Finset Real Metric
open scoped Classical Topology
noncomputable section

namespace ThreeSat.Slope

open ThreeSat.Stencil ThreeSat.Enclosure ThreeSat.Packet ThreeSat.Linear
open scoped ComplexConjugate
set_option exponentiation.threshold 1024

open MeasureTheory ThreeSat.Info ThreeSat.Tree ThreeSat.Mellin ThreeSat.Thin ThreeSat.Coordinate
open scoped NNReal

open ThreeSat.Radar ThreeSat.Analytic ThreeSat.Spectrum ThreeSat.Weights

open ThreeSat.Stability ThreeSat.Hardy ThreeSat.Reference ThreeSat.Quadrature ThreeSat.Mesh

open ThreeSat.Tint hiding Chart

open ThreeSat.Euclid (Cap)


def energyQ (r s : ℕ) (Q x : Mat) :=
  Euclid.total r s (fun k l => Q k l * (x k l)^2)
def side (r s : ℕ) (X : Sheet) (v : ℝ) :=
  Euclid.total r s (field X cv) +
  v*(Euclid.radius r s (field X ca)+v/2) +
  Euclid.radius r s (field X cb)*(Euclid.radius r s (field X ce)+v)

theorem local_estimate {Q A B V e x y b t : ℝ} (hd : Q ∈ Icc (0:ℝ) 1)
    (hb : 0 ≤ b) (hB : 0 ≤ B)
    (ht : t ≤ V + A*(b*x+y) + Q*(b*x+y)^2/2 + B*|e| + B*|b*x+y|) :
    t ≤ V + b*(A*x) + (b^2/2)*(Q*x^2) + A*y + (1/2)*y^2 +
      B*|e| + B*|y| + b*(|y| * |x|) + b*(B*|x|) := by
  have hw : Q*y^2 ≤ y^2 := mul_le_of_le_one_left (sq_nonneg _) hd.2
  have hv : Q*(x*y) ≤ |y| * |x| := by
    refine le_trans (mul_le_mul_of_nonneg_left (le_abs_self _) hd.1) ?_
    rw [abs_mul,mul_comm |y|]
    exact mul_le_of_le_one_left (by positivity) hd.2
  have hz := abs_add_le (b*x) y
  rw [abs_mul,abs_of_nonneg hb] at hz
  linarith only [ht,hw,mul_le_mul_of_nonneg_left hv hb,mul_le_mul_of_nonneg_left hz hB]

variable {r s : ℕ} {u v b : ℝ} {x y : Mat}

theorem abs_cap (h : Cap r s x u) : Cap r s (fun i j => |x i j|) u :=
  h.dominate fun _ _ _ _ => by rw [abs_abs]

theorem total_le (h : Cap r s x u) (k : Cap r s y v) :
    Euclid.total r s (fun i j => x i j*y i j) ≤ u*v :=
  (le_abs_self _).trans (h.pair k)

theorem estimate (hb : 0 ≤ b) (hx : Cap r s x u) (hy : Cap r s y v)
    {t Q : Mat} {X : Sheet}
    (ht : ∀ i < r, ∀ j < s,
      t i j ≤ field X cv i j + b*(field X ca i j*x i j) + (b^2/2)*(Q i j*x i j^2) +
        field X ca i j*y i j + (1/2)*y i j^2 + field X cb i j*|field X ce i j| +
        field X cb i j*|y i j| + b*(|y i j| * |x i j|) + b*(field X cb i j*|x i j|)) :
    Euclid.total r s t ≤ side r s X v + b*Euclid.dot r s (field X ca) x +
      (b^2/2)*energyQ r s Q x + b*(v+Euclid.radius r s (field X cb))*u := by
  have ha := Euclid.rad r s (field X ca)
  have he := Euclid.rad r s (field X ce)
  have hd := Euclid.rad r s (field X cb)
  refine (Euclid.mono ht).trans ?_
  simp only [Euclid.add,Euclid.mul]
  unfold side Euclid.dot energyQ
  have hh := hy.bound
  unfold Euclid.energy at hh
  linarith only [hh,total_le ha hy,total_le hd (abs_cap he),total_le hd (abs_cap hy),
    mul_le_mul_of_nonneg_left (total_le (abs_cap hy) (abs_cap hx)) hb,
    mul_le_mul_of_nonneg_left (total_le hd (abs_cap hx)) hb]

end ThreeSat.Slope

