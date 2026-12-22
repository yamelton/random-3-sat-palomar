module
public import Bypass21.Design
import all Bypass21.Design
public import TrackMidpoint.Discount21
import all TrackMidpoint.Discount21
public import Bypass21.Replay
import all Bypass21.Replay
public import ThreeSat.Batch.Quadratic
import all ThreeSat.Batch.Quadratic
@[expose] public section


/-! Interpretation of the endpoint design's coordinates and its quadratic form. -/
open MeasureTheory Set Real Finset Filter ThreeSat.Stability ThreeSat.Info
open scoped ComplexConjugate NNReal Classical Topology
noncomputable section

namespace Bypass21
open ThreeSat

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


open ThreeSat.Batch (Ready readU lookup_map lookup_eq lookup_sum Sample atPoint all main)
open ThreeSat.Linear (quad)

def positions : Batch.Support := Table.support.toArray
def sizes := positions.map fun p => (Table.U p.1 p.2 : ℤ)
abbrev posn := Phase.lookup positions

theorem ready (i : ℕ) (hi : i < positions.size) :
    Ready (posn i) ∧ |readU (Phase.lookup sizes i)| ≤ 9 := by
  have hm : posn i ∈ Table.support := by
    unfold posn
    rw [lookup_eq hi]
    exact List.mem_toArray.mp (Array.getElem_mem hi)
  have he := of_decide_eq_true (List.all_eq_true.mp Table.ready _ hm)
  refine ⟨⟨he.1,he.2.1⟩,?_⟩
  have hx (a : ℕ) (ha : a ≤ 9*10^9) : |readU a| ≤ 9 := by
    rw [readU,Int.cast_natCast,abs_of_nonneg (div_nonneg (Nat.cast_nonneg _) (by norm_num)),
      div_le_iff₀ (by norm_num)]
    exact_mod_cast ha
  rw [sizes,lookup_map hi]
  exact hx _ he.2.2

theorem expand (f : Batch.Entry → ℝ) :
    ∑ p ∈ design.S, f p = ∑ i ∈ range positions.size, f (posn i) := by
  rw [show design.S=Table.support.toFinset by rfl,List.sum_toFinset f Table.nodup,
    lookup_sum]
  rfl

theorem scale_eq {i : ℕ} (hi : i ∈ range positions.size) :
    design.scale (posn i) = readU (Phase.lookup sizes i) := by
  have ht := mem_range.mp hi
  have hm : posn i ∈ design.S := by
    change Phase.lookup positions i ∈ Table.support.toFinset
    rw [lookup_eq ht,List.mem_toFinset]
    exact List.mem_toArray.mp (Array.getElem_mem ht)
  rw [Split.Design.scale,if_pos hm,sizes,lookup_map ht,readU,Int.cast_natCast]
  rfl

def input (y : Split.Vector) (i : ℕ) := y (posn i)
def baseMatrix (i j : ℕ) :=
  Linear.eye (1-Batch.fee (posn i).1 (Phase.lookup sizes i)) i j

theorem base_matrix (y : Split.Vector) :
    quad positions.size baseMatrix (input y) =
      (∑ p ∈ design.S, y p^2) -
      (design.cap+1/100000)*Split.dot design.S (design.amps y) (design.amps y) := by
  rw [quad,Split.dot,expand,expand,mul_sum,← sum_sub_distrib]
  refine sum_congr rfl fun i hi => ?_
  rw [sum_eq_single_of_mem i hi (by intro j _ hj; simp [baseMatrix,Linear.eye,Ne.symm hj]),
    baseMatrix,Linear.eye,if_pos rfl,Batch.fee,Split.Design.amps,scale_eq hi,input]
  rw [show Curvature.design.cap = ((1:ℝ)-282/1000)⁻¹ by rfl,
    show design.cap = ((1:ℝ)-282/1000)⁻¹ by rfl]
  ring

def vector (u v : Batch.Sample) (i : ℕ) :=
  readU (Phase.lookup sizes i) * atPoint (posn i) u v

theorem vector_sum (y : Split.Vector) (u v : Batch.Sample) :
    ∑ i ∈ range positions.size, vector u v i*input y i =
      design.form y (rowS 20 u.2,rowT 20 v.2) := by
  rw [Split.Design.form,Split.poly,expand]
  refine sum_congr rfl fun i hi => ?_
  rw [vector,input,atPoint,Split.Design.amps,scale_eq hi]
  ring

def rank (A : Densities) (u v : Batch.Sample) (i j : ℕ) :=
  2*Bypass21.mass A u v*(vector u v i * vector u v j)

theorem expand_form (A : Densities) :
    Replay.form A positions sizes =
      fun i j => baseMatrix i j + ∑ u ∈ all, ∑ v ∈ all, rank A u v i j := by
  funext i j
  rw [Replay.form,Batch.main,Replay.signed_eq,show Replay.mass = Bypass21.mass by rfl,mul_sum]
  simp only [baseMatrix,posn]
  rw [add_right_inj]
  refine sum_congr rfl fun u _ => ?_
  rw [mul_sum]
  refine sum_congr rfl fun v _ => ?_
  unfold rank vector posn
  ring

theorem quad_sum (A : Densities) (y : Split.Vector) :
    quad positions.size (Replay.form A positions sizes) (input y) =
      quad positions.size baseMatrix (input y) + measured design A y := by
  rw [expand_form,Linear.quad_add,Linear.quad_sum _ _ (fun u i j => ∑ v ∈ all, rank A u v i j),
    measured]
  refine congrArg (_ + ·) (sum_congr rfl fun u _ => ?_)
  rw [Linear.quad_sum _ _ (rank A u)]
  refine sum_congr rfl fun v _ => ?_
  unfold rank
  rw [Linear.quad_mul _ _ (fun i j => vector u v i*vector u v j),Linear.quad_rank,vector_sum]

#print axioms ready
#print axioms quad_sum
end Bypass21
