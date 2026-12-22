module
public import ThreeSat.Cascade.Row
import all ThreeSat.Cascade.Row
@[expose] public section

open Set Filter Finset Real Metric
open scoped Classical Topology
noncomputable section

namespace ThreeSat.Cascade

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


open ThreeSat.Limit (atRate atH sizeD center)


theorem first_pos : 0 < first := by decide
theorem enough : first ≤ right.size := by decide +kernel

theorem pair_sum (n m : ℕ) (f : ℕ → ℝ) :
    ∑ i ∈ range (n*m), f i = ∑ i ∈ range n, ∑ j ∈ range m, f (m*i+j) := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [Nat.succ_mul,Finset.sum_range_add,ih,sum_range_succ,mul_comm m n]

theorem even_sum (n : ℕ) (f : ℕ → ℝ) :
    ∑ i ∈ range (2*n), f i = ∑ i ∈ range n, (f (2*i)+f (2*i+1)) := by
  rw [mul_comm 2 n,pair_sum]
  simp [sum_range_succ]

theorem flatten (n m : ℕ) (f : Mat) :
    ∑ x ∈ range (n*m), f (x/m) (x%m) = Euclid.total n m f := by
  by_cases hm : m=0
  · simp [hm,Euclid.total]
  rw [pair_sum]
  refine sum_congr rfl fun i _ => sum_congr rfl fun j hj => ?_
  rw [Nat.mul_add_mod,Nat.mul_add_div (Nat.pos_of_ne_zero hm),Nat.mod_eq_of_lt (mem_range.mp hj),
    Nat.div_eq_of_lt (mem_range.mp hj),add_zero]

def component (p : Beam) (x j : ℕ) :=
  if j/2=x%first then
    if j%2=0 then part p.re (x/first) else part p.im (x/first)
  else 0

def coordSum (p : Beam) (x : ℕ) (f : Linear.Vec) :=
  f (2*(x%first))*part p.re (x/first)+f (2*(x%first)+1)*part p.im (x/first)

theorem even_component (p : Beam) (x j : ℕ) :
    component p x (2*j) = if j=x%first then part p.re (x/first) else 0 := by
  simp [component]

theorem odd_component (p : Beam) (x j : ℕ) :
    component p x (2*j+1) = if j=x%first then part p.im (x/first) else 0 := by
  rw [component,Nat.mul_add_mod,Nat.mul_add_div (by decide : 2>0)]
  simp

theorem component_sum (p : Beam) (x : ℕ) (f : Linear.Vec) :
    ∑ i ∈ range small, f i*component p x i = coordSum p x f := by
  rw [small,even_sum]
  simp only [even_component,odd_component,mul_ite,mul_zero,sum_add_distrib,
    Finset.sum_ite_eq',if_pos (mem_range.mpr (Nat.mod_lt x first_pos))]
  rfl

end ThreeSat.Cascade
