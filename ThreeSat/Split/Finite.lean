module
public import ThreeSat.Binomial.Project
import all ThreeSat.Binomial.Project
@[expose] public section


/-! Computing the norm of the remainder of an arbitrary finite
linear combination of real columns. -/
open MeasureTheory Set Real Finset Filter ThreeSat.Stability ThreeSat.Info
open scoped ComplexConjugate NNReal Classical Topology
noncomputable section

namespace ThreeSat.Split

open ThreeSat.Tree ThreeSat.Thin ThreeSat.Extremum ThreeSat.Blind

open ThreeSat.Mellin

open ThreeSat.Binomial

abbrev Vector := Index → ℝ
def poly (S : Finset Index) (v : Vector) (z : Node) :=
  ∑ m ∈ S, unitCol m z * v m
def dot (S : Finset Index) (v w : Vector) := ∑ m ∈ S, Info.weight m.1 * v m * w m
def diff (E D : Experiment) (z : Node) := linear E z-linear D z

theorem poly_meas (S : Finset Index) (v : Vector) : Measurable (poly S v) :=
  Finset.measurable_fun_sum S (fun m _ =>
    (Complex.continuous_re.measurable.comp (col_meas m)).mul measurable_const)

variable {E D : Experiment} {F : Frame} {S : Finset Index} {v w : Vector}
   {g : Node → ℝ}

theorem dot_mean (h : ∀ i ∈ S, Mean F.law (fun z => 2*g z*unitCol i z)
    (Info.weight i.1 * v i)) (w : Vector) :
    Mean F.law (fun z => 2*g z*poly S w z) (dot S v w) := by
  refine (Mean.finite_sum S fun i hi => (h i hi).mul (w i)).congr ?_
  intro z
  simp only [poly,mul_sum,mul_assoc]

theorem poly_norm (F : Frame) (S : Finset Index) (v : Vector) :
    Mean F.law (fun z => 2*poly S v z^2) (dot S v v) := by
  have he (m : Index) (hm : m ∈ S) :
      Mean F.law (fun z => 2*poly S v z*unitCol m z) (Info.weight m.1*v m) := by
    refine (Mean.finite_sum S (fun i _ => (units F i m).mul (v i))).congr ?_ ?_
    · intro z; simp only [poly,mul_sum,sum_mul]
      exact sum_congr rfl fun i _ => by ring
    rw [sum_eq_single_of_mem m hm (by intro i _ hi; simp [hi]),if_pos rfl]
  exact (dot_mean he v).congr (fun z => by ring)

theorem residual (F : Frame) (h : E.Calibrated) (d : D.Calibrated) (hp : E.prior = D.prior)
    (S : Finset Index) (v : Vector) :
    Mean F.law (fun z => 2*(diff E D z-poly S v z)^2)
      (norm2 E D - 2*dot S (Mellin.step E D) v + dot S v v) := by
  have hh := dot_mean (F := F) (S := S) (fun i _ => diff_projection F h d hp i) v
  refine (((real_isometry F h d hp).sub (hh.scale 2)).add (poly_norm F S v)).congr ?_
  intro z; rw [diff]; ring

theorem norm2_sum (h : E.Calibrated) (d : D.Calibrated) (hp : E.prior = D.prior) :
    HasSum (fun m => Info.weight m.1 * Mellin.step E D m^2) (norm2 E D) :=
  (norm_sum h d hp).summable.hasSum

theorem entry_bound (h : E.Calibrated) (d : D.Calibrated) (hp : E.prior = D.prior)
    {k b : ℝ} (S : Finset Index) (v y : Vector)
    (he : ∀ m ∈ S, Info.weight m.1 * Mellin.step E.warning D.warning m^2 -
      2*(Info.weight m.1 * Mellin.step E.warning D.warning m * v m) +
      Info.weight m.1 * v m * v m + k*y m^2 ≤ b * fare E D m)
    (ht : ∀ m ∉ S, Info.weight m.1 * Mellin.step E.warning D.warning m^2 ≤ b * fare E D m) :
    norm2 E.warning D.warning - 2*dot S (Mellin.step E.warning D.warning) v +
      dot S v v + k*∑ m ∈ S, y m^2 ≤ b*totalCost E D := by
  have hh : E.warning.prior = D.warning.prior := by
    rw [Experiment.warning_prior,Experiment.warning_prior,hp]
  have hs := ((fare_total h d hp).mul_left b).sub (norm2_sum (h.power 1) (d.power 1) hh)
  have hc := sum_le_hasSum S (fun i hi => sub_nonneg.mpr (ht i hi)) hs
  have hn := sum_le_sum he
  simp only [sum_add_distrib,sum_sub_distrib,← mul_sum,dot] at *
  simp only [Experiment.warning] at hc hn ⊢
  linarith only [hc,hn]
end ThreeSat.Split
