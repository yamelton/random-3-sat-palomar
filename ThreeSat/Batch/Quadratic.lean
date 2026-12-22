module
public import ThreeSat.Batch.Certificate
import all ThreeSat.Batch.Certificate
@[expose] public section


/-! Quadratic form of the exact matrix. -/
open MeasureTheory Set Real Finset Filter ThreeSat.Stability ThreeSat.Info
open scoped ComplexConjugate NNReal Classical Topology
noncomputable section

namespace ThreeSat.Batch

open ThreeSat.Tree ThreeSat.Thin ThreeSat.Extremum ThreeSat.Mellin

open ThreeSat.Polarized

open ThreeSat.Coordinate ThreeSat.Analytic
open Complex (I)

open ThreeSat.Hardy ThreeSat.Reference ThreeSat.Quadrature Metric

open ThreeSat.Enclosure
set_option exponentiation.threshold 1024

open ThreeSat.Mesh ThreeSat.Blind

open ThreeSat.Discount ThreeSat.Weights ThreeSat.Enclosure

open ThreeSat.Spectrum (Densities)


open ThreeSat.Curvature (design)
open ThreeSat.Linear (quad)

def input (y : Split.Vector) (i : ℕ) := y (posn i)
def baseMatrix (i j : ℕ) :=
  Linear.eye (1-fee (posn i).1 (Phase.lookup sizes i)) i j

theorem base_matrix (y : Split.Vector) :
    quad positions.size baseMatrix (input y) =
      (∑ p ∈ design.S, y p^2) -
      (design.cap+1/100000)*Split.dot design.S (design.amps y) (design.amps y) := by
  rw [quad,Split.dot,expand,expand,mul_sum,← sum_sub_distrib]
  refine sum_congr rfl fun i hi => ?_
  rw [sum_eq_single_of_mem i hi (by intro j _ hj; simp [baseMatrix,Linear.eye,Ne.symm hj]),
    baseMatrix,Linear.eye,if_pos rfl,fee,Split.Design.amps,scale_eq hi,input]
  ring

def vector (u v : Sample) (i : ℕ) :=
  readU (Phase.lookup sizes i) * atPoint (posn i) u v

theorem vector_sum (y : Split.Vector) (u v : Sample) :
    ∑ i ∈ range positions.size, vector u v i*input y i =
      design.form y (rowS 20 u.2,rowT 20 v.2) := by
  rw [Split.Design.form,Split.poly,expand]
  refine sum_congr rfl fun i hi => ?_
  rw [vector,input,atPoint,Split.Design.amps,scale_eq hi]
  ring

def rank (A : Densities) (u v : Sample) (i j : ℕ) :=
  2*mass A u v*(vector u v i * vector u v j)

theorem expand_form (A : Densities) :
    form A positions sizes =
      fun i j => baseMatrix i j + ∑ u ∈ all, ∑ v ∈ all, rank A u v i j := by
  funext i j
  rw [form,main,signed_eq,mul_sum]
  simp only [baseMatrix,posn]
  rw [add_right_inj]
  refine sum_congr rfl fun u _ => ?_
  rw [mul_sum]
  refine sum_congr rfl fun v _ => ?_
  unfold rank vector posn
  ring

def measured (A : Densities) (y : Split.Vector) :=
  ∑ u ∈ all, ∑ v ∈ all, 2*mass A u v*design.form y (rowS 20 u.2,rowT 20 v.2)^2

theorem quad_sum (A : Densities) (y : Split.Vector) :
    quad positions.size (form A positions sizes) (input y) =
      quad positions.size baseMatrix (input y) + measured A y := by
  rw [expand_form,Linear.quad_add,Linear.quad_sum _ _ (fun u i j => ∑ v ∈ all, rank A u v i j),
    measured]
  refine congrArg (_ + ·) (sum_congr rfl fun u _ => ?_)
  rw [Linear.quad_sum _ _ (rank A u)]
  refine sum_congr rfl fun v _ => ?_
  unfold rank
  rw [Linear.quad_mul _ _ (fun i j => vector u v i*vector u v j),Linear.quad_rank,vector_sum]

end ThreeSat.Batch
