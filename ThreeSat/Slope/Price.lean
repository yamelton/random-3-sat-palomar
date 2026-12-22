module
public import SatLift
import all SatLift
public import ThreeSat.Slope.Curve
import all ThreeSat.Slope.Curve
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

open ThreeSat.Tint


structure Base (u : ℝ) (x : Fixed) : Prop where
  dom : lift x.u R ∈ Icc (-26:ℝ) 0
  above : u ≤ lift x.u R
  close : min 1 (lift x.u R - u) ≤ lift x.e R
  up : HoldsUp x.eu (exp (lift x.u R))

structure Top (g : ℝ) (y : Roof) : Prop where
  dom : lift y.g R ∈ Icc (-26:ℝ) 0
  above : g ≤ lift y.g R
  up : exp (lift y.g R) ≤ lift y.eg Z

def GoodStep (x : Fixed) (y : Roof) (p : ℤ) :=
  lift p P ∈ Icc (-26:ℝ) 26 ∧ lift x.u R + lift p P ≤ lift y.g R

variable {g u : ℝ} {x : Fixed} {y : Roof} {p : ℤ}

theorem scaled (p : ℤ) : lift (p*(R/P)) R = lift p P := by
  rw [lift,Int.cast_mul,lift]
  norm_num [R,P]
  ring

theorem goodStep (a : Base u x) (b : Top g y) (v z : ℤ) (cut : Bool) :
    GoodStep x y (choose x y v z cut) := by
  have he : lift (choose x y v z cut) P ≤ lift y.g R - lift x.u R := by
    have hu := (lift_floor (y.g-x.u) (show (0:ℝ) < ((R/P:ℤ):ℝ) by norm_num [R,P]) Ppos).1
    rw [show (R/P)*P=R by decide,lift, lift,Int.cast_sub,sub_div] at hu
    rw [choose]
    rw [lift_max Ppos,lift_min Ppos]
    refine max_le ?_ ((min_le_left _ _).trans hu)
    rw [show lift (-26*P) P = -26 by norm_num [lift,P]]
    linarith only [a.dom.2,b.dom.1]
  refine ⟨⟨?_,he.trans (by linarith only [a.dom.1,b.dom.2])⟩,by linarith only [he]⟩
  rw [show (-26:ℝ)=lift (-26*P) P by norm_num [lift,P]]
  exact lift_le Ppos (le_max_left _ _)

def index (x : Fixed) (y : Roof) (p : ℤ) :=
  ((y.g - x.u - p*(R/P))/(R/L)).toNat

theorem index_le (a : Base u x) (b : Top g y) (h : GoodStep x y p) :
    index x y p ≤ maxH ∧
    lift x.u R + lift p P ≤ lift y.g R - (index x y p:ℝ)/L := by
  let k := y.g - x.u - p*(R/P)
  have he : lift k R = lift y.g R-lift x.u R-lift p P := by
    rw [← scaled p]
    simp only [k,lift,Int.cast_sub,sub_div]
  have hk : 0 ≤ k := by
    have hv : 0 ≤ lift k R := by rw [he]; linarith only [h.2]
    rw [lift,le_div_iff₀ Rpos,zero_mul] at hv
    exact_mod_cast hv
  have hw : (index x y p:ℝ)/L ≤ lift k R := by
    have hu := (lift_floor k (show (0:ℝ) < ((R/L:ℤ):ℝ) by norm_num [R,L]) Lpos).1
    rw [show R/L*L=R by decide] at hu
    rw [← Int.cast_natCast,show ((index x y p:ℕ):ℤ) = k/(R/L) by
      exact Int.toNat_of_nonneg (Int.ediv_nonneg hk (by decide))]
    exact hu
  rw [he] at hw
  refine ⟨?_,by linarith only [hw]⟩
  have hy : (index x y p:ℝ)/L ≤ 52 := by linarith only [hw,b.dom.2,a.dom.1,h.1.1]
  have hv := (div_le_iff₀ Lpos).mp hy
  norm_num [L] at hv
  exact hv

end ThreeSat.Slope
