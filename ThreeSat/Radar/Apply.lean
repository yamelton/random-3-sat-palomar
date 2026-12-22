module
public import ThreeSat.Radar.Tensor
import all ThreeSat.Radar.Tensor
@[expose] public section


/-! The finite real-linear map between the moment array and the mesh. -/
open Set Filter Finset Real Metric
open scoped Classical Topology
noncomputable section

namespace ThreeSat.Radar

open ThreeSat.Stencil ThreeSat.Enclosure ThreeSat.Packet ThreeSat.Linear
open scoped ComplexConjugate
set_option exponentiation.threshold 1024

open MeasureTheory ThreeSat.Info ThreeSat.Tree ThreeSat.Mellin ThreeSat.Thin ThreeSat.Coordinate
open scoped NNReal

open ThreeSat.Euclid (Cap)

def gain (p q : Beam) (i j : ℕ) := (matrix p i * matrix q j).re

def U (A B : Chart) (d : Mat) (k l : ℕ) :=
  ∑ i ∈ range left.size, ∑ j ∈ range right.size,
    gain (beam A k) (beam B l) i j * d i j

def adj (A B : Chart) (r s : ℕ) (d : Mat) (i j : ℕ) :=
  ∑ k ∈ range r, ∑ l ∈ range s, gain (beam A k) (beam B l) i j * d k l

def columnAt (A : Chart) (d : Mat) (k j : ℕ) :=
  Action A k left.size (fun i => d i j)
def line (B : Chart) (z : ℕ → ℂ) (l : ℕ) :=
  ∑ j ∈ range right.size, (z j * matrix (beam B l) j).re

variable (A B : Chart)

theorem by_line (d : Mat) (k l : ℕ) :
    U A B d k l = line B (columnAt A d k) l := by
  rw [U,sum_comm]
  refine sum_congr rfl fun j _ => ?_
  simp only [columnAt,Action,sum_mul,Complex.re_sum]
  refine sum_congr rfl fun i _ => ?_
  rw [gain,mul_right_comm (matrix _ i) (↑(d i j))]
  simp only [Complex.mul_re,Complex.ofReal_re,Complex.ofReal_im,mul_zero,sub_zero]

theorem U_add (d f : Mat) :
    U A B (fun i j => d i j + f i j) = fun k l => U A B d k l + U A B f k l := by
  funext k l
  simp only [U,mul_add,sum_add_distrib]

theorem U_sub (d f : Mat) :
    U A B (fun i j => d i j - f i j) = fun k l => U A B d k l - U A B f k l := by
  funext k l
  simp only [U,mul_sub,sum_sub_distrib]

theorem U_scale (d : Mat) (c : ℝ) :
    U A B (fun i j => c*d i j) = fun k l => c*U A B d k l := by
  funext k l
  simp only [U,mul_sum]
  exact sum_congr rfl fun _ _ => sum_congr rfl fun _ _ => by ring

theorem duality (r s : ℕ) (d f : Mat) :
    Euclid.dot r s f (U A B d) = Euclid.dot left.size right.size (adj A B r s f) d := by
  simp only [Euclid.dot,Euclid.total,U,adj,mul_sum,sum_mul]
  simp_rw [← Finset.sum_product' (range left.size) (range right.size),
    ← Finset.sum_product' (range r) (range s)]
  rw [sum_comm]
  exact sum_congr rfl fun _ _ => sum_congr rfl fun _ _ => by ring

variable {A B}

theorem line_formula (B : Chart) (z : ℕ → ℂ) (l : ℕ) :
    line B z l = (Action B l right.size (fun j => (z j).re)).re -
      (Action B l right.size (fun j => (z j).im)).im := by
  simp only [line,Action,Complex.re_sum,Complex.im_sum,Complex.mul_re,Complex.mul_im,
    Complex.ofReal_re,Complex.ofReal_im,mul_zero,sub_zero,zero_add,← sum_sub_distrib]
  exact sum_congr rfl fun _ _ => by ring

theorem row_bound (h : Valid false B) (z : ℕ → ℂ) :
    ∑ l ∈ range B.size, line B z l ^ 2 ≤ 2*(1014/1000)*(∑ j ∈ range right.size, ‖z j‖^2) := by
  have he : Limited B right.size (1014/1000) := by simpa [slope,nodes,ceiling] using h.op
  let x (j : ℕ) := (z j).re
  let y (j : ℕ) := (z j).im
  have hh (l : ℕ) :
      line B z l ^ 2 ≤ 2*(‖Action B l right.size x‖^2 + ‖Action B l right.size y‖^2) := by
    rw [line_formula]
    change ((Action B l right.size x).re - (Action B l right.size y).im)^2 ≤ _
    generalize Action B l right.size x = u
    generalize Action B l right.size y = v
    rw [Complex.sq_norm,Complex.sq_norm,Complex.normSq_apply,Complex.normSq_apply]
    linarith only [sq_nonneg u.im,sq_nonneg v.re,sq_nonneg (u.re+v.im)]
  have hw : ∑ j ∈ range right.size, ‖z j‖^2 = len right.size x + len right.size y := by
    simp only [x,y,len,Complex.sq_norm,Complex.normSq_apply,← sq,sum_add_distrib]
  apply (sum_le_sum (fun l _ => hh l)).trans
  rw [← mul_sum,sum_add_distrib,hw]
  linarith only [he x,he y]

theorem U_bound (ha : Valid true A) (hb : Valid false B) {d : Mat} {v : ℝ}
    (hd : Cap left.size right.size d v) : Cap A.size B.size (U A B d) (3/2*v) := by
  have hu : Limited A left.size (1026/1000) := by simpa [slope,nodes,ceiling] using ha.op
  have hx := (sum_le_sum (s:=range right.size)
    (fun j _ => hu (fun i => d i j)))
  simp only [len,← mul_sum] at hx
  rw [sum_comm,sum_comm (s:=range right.size)] at hx
  have hw := sum_le_sum (s:=range A.size)
    (fun k _ => row_bound hb (columnAt A d k))
  rw [← mul_sum] at hw
  refine ⟨mul_nonneg (by norm_num) hd.pos,?_⟩
  have hi := hd.bound
  simp only [Euclid.energy,Euclid.total,by_line,columnAt] at hi hw ⊢
  linarith only [hi,hx,hw,sq_nonneg v]

end ThreeSat.Radar
