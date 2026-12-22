module
public import ThreeSat.Cascade.Vectors
import all ThreeSat.Cascade.Vectors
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


def flat (d : Mat) (x : ℕ) := d (x/first) (x%first)

def strip (d : Mat) (i j : ℕ) := d i (first+j)

def scaleD (G : Limit.Grid) (d : Mat) (i j : ℕ) := sizeD G i j * d i j

def dotF (u : Mat) := Euclid.dot left.size right.size F u

def smallDot (u : Mat) := Euclid.dot left.size first F u
def largeDot (u : Mat) := Euclid.dot left.size (right.size-first) (strip F) (strip u)

def massSmall (d : Mat) := Euclid.energy left.size first d
def massLarge (d : Mat) := Euclid.energy left.size (right.size-first) (strip d)

theorem split_sum (f : Mat) :
    Euclid.total left.size right.size f =
      Euclid.total left.size first f + Euclid.total left.size (right.size-first) (strip f) := by
  simp only [Euclid.total,strip,← sum_add_distrib,← sum_range_add,Nat.add_sub_of_le enough]

theorem dot_split (u : Mat) : dotF u = smallDot u + largeDot u :=
  split_sum (fun i j => F i j * u i j)
theorem mass_split (d : Mat) : Euclid.energy left.size right.size d = massSmall d + massLarge d :=
  split_sum (fun i j => d i j ^ 2)
theorem flat_len (d : Mat) : len (left.size*first) (flat d) = massSmall d :=
  flatten _ _ (fun i j => d i j^2)

theorem flat_rank (G : Limit.Grid) (d : Mat) :
    (∑ i ∈ range (left.size*first), face G i*flat d i) = smallDot (scaleD G d) := by
  refine Eq.trans (flatten _ _ (fun i j => weight G i j*d i j)) ?_
  simp only [weight,mul_assoc,smallDot,Euclid.dot,scaleD]

theorem flat_component (A : Chart) (u : Mat) (k i : ℕ) (hi : i < small) :
    applyT (left.size*first) (component (beam A k)) (flat u) i = smallVec A u k i := by
  have he : i/2 < first := by unfold small at hi; omega
  rw [applyT,pair_sum,smallVec,plane,columnAt,Radar.Action]
  have hw (x j : ℕ) (hj : j < first) :
      component (beam A k) (first*x+j) i * flat u (first*x+j) =
        if i/2=j then
          (if i%2=0 then part (beam A k).re x else part (beam A k).im x)*u x j
        else 0 := by
    rw [component,flat,Nat.mul_add_div first_pos,Nat.mul_add_mod,Nat.div_eq_of_lt hj,
      Nat.mod_eq_of_lt hj,add_zero,ite_mul,zero_mul]
  have hv (x : ℕ) :
      ∑ j ∈ range first, component (beam A k) (first*x+j) i * flat u (first*x+j) =
        (if i%2=0 then part (beam A k).re x else part (beam A k).im x)*u x (i/2) := by
    rw [sum_eq_single_of_mem (i/2) (mem_range.mpr he)]
    · rw [hw x _ he,if_pos rfl]
    intro j hj hj'
    rw [hw x _ (mem_range.mp hj),if_neg (Ne.symm hj')]
  by_cases hh : i%2=0 <;> simp only [hv,hh,if_true,if_false,Complex.re_sum,Complex.im_sum,
    Radar.matrix,Complex.mul_re,Complex.mul_im,Complex.ofReal_re,Complex.ofReal_im,mul_zero,
    sub_zero,zero_add]

theorem forms_eq (A : Chart) (t : Forms) (r : ℕ) (u : Mat) :
    quad (left.size*first) (reducedEntry A t r) (flat u) =
      ∑ k ∈ range r, quad small (readS (get t k)) (smallVec A u k) := by
  rw [reduced_quad_eq]
  refine sum_congr rfl fun k _ => sum_congr rfl fun i hi => sum_congr rfl fun j hj => ?_
  rw [flat_component A u k _ (mem_range.mp hi),flat_component A u k _ (mem_range.mp hj)]

end ThreeSat.Cascade

