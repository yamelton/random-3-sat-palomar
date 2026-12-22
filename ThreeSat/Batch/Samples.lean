module
public import CertifiedDecision
public import ThreeSat.Batch.Matrix
import all ThreeSat.Batch.Matrix
public meta import ThreeSat.Batch.Matrix
@[expose] public section


/-! Expanding the grouped products at the original sample positions. -/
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


abbrev Sample := Σ _ : ℕ, Pick
def all : Finset Sample := (range G).sigma fun i => (block i).toFinset

set_option linter.constructorNameAsVariable false in
theorem member {u : Sample} (hu : u ∈ all) : u.1 < G ∧ u.2 ∈ block u.1 := by
  rcases u with ⟨i,p⟩
  rw [all,Finset.mem_sigma,Finset.mem_range,List.mem_toFinset] at hu
  exact hu

theorem unique {i : ℕ} (hi : i < G) : (block i).Nodup := by
  have he : (List.range G).all (fun i => decide (block i).Nodup) = true := by record_decision
  simp only [List.all_eq_true,List.mem_range,decide_eq_true_eq] at he
  exact he i hi

theorem samples (f : Pick → ℝ) :
    ∑ p ∈ retained, f p = ∑ u ∈ all, f u.2 := by
  rw [group_sum,all,Finset.sum_sigma]
  exact sum_congr rfl fun i hi => (List.sum_toFinset f (unique (mem_range.mp hi))).symm

theorem separate (f g : Pick → ℝ) :
    pair (fun i => ((block i).map f).sum) (fun j => ((block j).map g).sum) =
      ∑ u ∈ all, ∑ v ∈ all, W u.1 v.1 * (f u.2 * g v.2) := by
  simp only [pair,bil,applyW,all,Finset.sum_sigma]
  refine sum_congr rfl fun i hi => ?_
  rw [sum_comm (t:=range G),mul_sum,← List.sum_toFinset f (unique (mem_range.mp hi))]
  refine sum_congr rfl fun j hj => ?_
  rw [← List.sum_toFinset g (unique (mem_range.mp hj)),mul_left_comm,sum_mul_sum]
  simp only [mul_sum]

open ThreeSat.Binomial

def atPoint (p : Entry) (u v : Sample) :=
  unitCol p (rowS 20 u.2,rowT 20 v.2)

def mass (A : Densities) (u v : Sample) := s A 20 u.2 * t A 20 v.2 * W u.1 v.1

def xy (A : Densities) (b c : Bool) (p q : Entry) (u v : Sample) :=
  W u.1 v.1 * (portion A true b c p.1 q.1 u.2 * portion A false b c p.2 q.2 v.2)

theorem true_eq (A : Densities) (b c : Bool) (p q : Entry) :
    truePair A b c p q = ∑ u ∈ all, ∑ v ∈ all, xy A b c p q u v :=
  separate _ _

theorem signed_eq (A : Densities) (p q : Entry) :
    signed A p q = ∑ u ∈ all, ∑ v ∈ all, mass A u v * (atPoint p u v * atPoint q u v) := by
  simp only [signed,true_eq,← sum_sub_distrib,← sum_add_distrib]
  refine sum_congr rfl fun u _ => sum_congr rfl fun v _ => ?_
  simp only [xy,portion,select,basis,mass,massAt,atPoint,unitCol,Binomial.col,
    Complex.mul_re,Nat.cast_ofNat,Bool.false_eq_true,if_false,if_true]
  ring

end ThreeSat.Batch
