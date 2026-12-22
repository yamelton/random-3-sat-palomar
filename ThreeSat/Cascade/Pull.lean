module
public import SatLow
import all SatLow
public import ThreeSat.Cascade.Flatten
import all ThreeSat.Cascade.Flatten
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


def pull (m : ℕ) (H P : Mat) (x y : ℕ) :=
  ∑ i ∈ range m, ∑ j ∈ range m, H i j * P x i * P y j

theorem pull_quad (m n : ℕ) (H P : Mat) (x : Linear.Vec) :
    quad n (pull m H P) x = quad m H (applyT n P x) := by
  simp only [quad,applyT,pull,sum_mul,mul_sum]
  simp_rw [← Finset.sum_product' (range n) (range n),
    ← Finset.sum_product' (range m) (range m)]
  rw [sum_comm]
  refine sum_congr rfl fun i _ => ?_
  simp only [Finset.sum_product]
  rw [sum_comm]
  exact sum_congr rfl fun _ _ => sum_congr rfl fun _ _ => by ring

def reducedEntry (A : Chart) (t : Forms) (r : ℕ) (x y : ℕ) :=
  ∑ k ∈ range r, pull small (readS (get t k)) (component (beam A k)) x y

theorem reduced_quad_eq (A : Chart) (t : Forms) (r n : ℕ) (x : Linear.Vec) :
    quad n (reducedEntry A t r) x =
    ∑ k ∈ range r, quad small (readS (get t k)) (applyT n (component (beam A k)) x) := by
  unfold reducedEntry
  rw [quad_sum n _ (fun k => pull small (readS (get t k)) (component (beam A k)))]
  exact sum_congr rfl fun k _ => pull_quad .. 

theorem pull_entry (p : Beam) (C : Block) (x y : ℕ) :
    pull small (readS C) (component p) x y =
      coordSum p x (fun i => coordSum p y (readS C i)) := by
  rw [← component_sum]
  refine sum_congr rfl fun i _ => ?_
  rw [← component_sum,sum_mul]
  exact sum_congr rfl fun _ _ => by ring

def innerEst (p : Beam) (C : Block) (x y : ℕ) :=
  lift (weighted p C (x%first) 0 y) S * part p.re (x/first) +
  lift (weighted p C (x%first) 1 y) S * part p.im (x/first)

theorem weighted_round (p : Beam) (C : Block) (j w x : ℕ) :
    |lift (weighted p C j w x) S - coordSum p x (readS C (2*j+w))| ≤ 1/(S:ℝ) := by
  let a := item C (2*j+w) (2*(x%first)) * val p.re (x/first) +
    item C (2*j+w) (2*(x%first)+1) * val p.im (x/first)
  have he : coordSum p x (readS C (2*j+w)) = lift a (R*S) := by
    simp only [a,coordSum,readS,lift,Radar.part,Int.cast_add,Int.cast_mul,add_div,
      div_mul_div_comm]
  rw [he]
  exact lift_round a Rpos S_pos

theorem entry_error (p : Beam) (C : Block) (x y : ℕ) :
    |pull small (readS C) (component p) x y - innerEst p C x y| ≤
    (|part p.re (x/first)| + |part p.im (x/first)|)/(S:ℝ) := by
  rw [abs_sub_comm,pull_entry,coordSum,innerEst,add_sub_add_comm,← sub_mul,← sub_mul,
    add_div]
  refine (abs_add_le ..).trans ?_
  have he := weighted_round p C (x%first) 0 y
  rw [add_zero] at he
  rw [abs_mul,abs_mul,div_eq_inv_mul,div_eq_inv_mul]
  simp only [one_div] at he
  exact add_le_add (mul_le_mul_of_nonneg_right he (abs_nonneg _))
    (mul_le_mul_of_nonneg_right (by simpa only [one_div] using weighted_round p C (x%first) 1 y) (abs_nonneg _))

end ThreeSat.Cascade
