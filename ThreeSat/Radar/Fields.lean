module
public import ThreeSat.Radar.Far
import all ThreeSat.Radar.Far
public import ThreeSat.Packet.Price
import all ThreeSat.Packet.Price
public import ThreeSat.Weights.Columns
import all ThreeSat.Weights.Columns
@[expose] public section


/-! Interpretation of the analytic tests at all possible probabilities.
The two normalizations allow for the isolated endpoint and the pole. -/
open Set Filter Finset Real Metric
open scoped Classical Topology
noncomputable section

namespace ThreeSat.Radar

open ThreeSat.Stencil ThreeSat.Enclosure ThreeSat.Packet ThreeSat.Linear
open scoped ComplexConjugate
set_option exponentiation.threshold 1024

open MeasureTheory ThreeSat.Info ThreeSat.Tree ThreeSat.Mellin ThreeSat.Thin ThreeSat.Coordinate
open scoped NNReal

def colS (p : Beam) := Mesh.rowS D0 p.key
def colT (p : Beam) := Mesh.rowT D0 p.key
def atS (p : Beam) (y : ℝ) := (eta p:ℂ)*atom (colS p) (1-y)
def atT (p : Beam) (y : ℝ) := (eta p:ℂ)*wave (colT p).val (1-y)

theorem exponentS (p : Beam) : exponent true p = (colS p).val := by
  apply Complex.ext <;>
    simp [exponent,power,colS,Mesh.rowS,Mesh.abscissa,D0,Spectrum.root,Spectrum.node] <;> ring

theorem exponentT (p : Beam) : exponent false p = (colT p).val + 2 := by
  apply Complex.ext <;>
    simp [exponent,power,colT,Mesh.rowT,Mesh.abscissa,D0,Spectrum.tail,Spectrum.node] <;> ring

variable {A : Chart} {y : ℝ}

theorem diffS (p : Beam) (hy : y < 1) :
    diff true left p (-log (1-y)) = model true left p y - atS p y := by
  have he := sub_pos.mpr hy
  simp [diff,mode,response,exponentS,Real.exp_log he,atS,atom,wave_exp he]

theorem diffT (p : Beam) (hy : y < 1) :
    diff false right p (-log (1-y)) =
      (model false right p y - atT p y) * ((1-y:ℝ):ℂ)^2 := by
  have he := sub_pos.mpr hy
  simp only [diff,mode,response,exponentT,Bool.false_eq_true,if_false,neg_neg,
    Complex.ofReal_neg,Real.exp_log he,sub_sub_cancel,atT,wave_exp he,sub_zero]
  rw [mul_add,Complex.exp_add,mul_two,Complex.exp_add,← Complex.ofReal_exp,Real.exp_log he]
  push_cast; ring

theorem left_all (hr : ready left.size A = true) (ht : run true left A = true)
    (hy : y ∈ Icc (0:ℝ) 1) :
    ∑ i ∈ range A.size, ‖model true left (beam A i) y - atS (beam A i) y‖^2 ≤
      (6/10^9:ℝ)^2 := by
  rcases hy.2.eq_or_lt with h|h
  · subst y
    simp [atS,atom,wave_zero,model,input,Packet.base]; positivity
  have hh := all_real (a:=true) hr ht
    (neg_nonneg.mpr (Real.log_nonpos (sub_pos.mpr h).le (sub_le_self 1 hy.1)))
  simp only [nodes,if_true,fun p => diffS p h] at hh
  exact hh

theorem right_all (hr : ready right.size A = true) (ht : run false right A = true)
    (hy : y ∈ Ico (0:ℝ) 1) :
    ∑ i ∈ range A.size, ‖model false right (beam A i) y - atT (beam A i) y‖^2 ≤
      (3/10^10*(1-y)⁻¹^2:ℝ)^2 := by
  have he := sub_pos.mpr hy.2
  have hh := all_real (a:=false) hr ht
    (neg_nonneg.mpr (Real.log_nonpos he.le (sub_le_self 1 hy.1)))
  simp only [nodes,Bool.false_eq_true,if_false,fun p => diffT p hy.2,norm_mul,
    norm_pow,Complex.norm_real,Real.norm_eq_abs,abs_of_pos he,mul_pow,← sum_mul] at hh
  rw [inv_pow,← div_eq_mul_inv,div_pow,le_div_iff₀ (by positivity)]
  exact hh

end ThreeSat.Radar
