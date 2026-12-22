module
public import ThreeSat.Phase.Transfer
import all ThreeSat.Phase.Transfer
public import ThreeSat.Enclosure.Exp
import all ThreeSat.Enclosure.Exp
public import ThreeSat.FixedLog.Accuracy
import all ThreeSat.FixedLog.Accuracy
public import ThreeSat.Reference.Table
import all ThreeSat.Reference.Table
public import SatPhase
import all SatPhase
@[expose] public section


/-! The two factors of each entry at an individual dyadic mark. -/
open MeasureTheory Set Real Finset Filter ThreeSat.Stability ThreeSat.Info
open scoped ComplexConjugate NNReal Classical Topology
noncomputable section

namespace ThreeSat.Phase

open ThreeSat.Tree ThreeSat.Thin ThreeSat.Extremum ThreeSat.Mellin

open ThreeSat.Polarized

open ThreeSat.Coordinate ThreeSat.Analytic
open Complex (I)

open ThreeSat.Hardy ThreeSat.Reference ThreeSat.Quadrature Metric

open ThreeSat.Enclosure
set_option exponentiation.threshold 1024


def arg (N j k : ℕ) : ℂ := ⟨j/2,k/(2*N)⟩
def point (p : Atom) := (p.1:ℝ)/Reference.square

variable {p : Atom} {N : ℕ}

def Site (p : Atom) : Prop := 0 < p.1 ∧ p.1 ≤ Reference.square

theorem point_ok (h : Site p) : point p ∈ Ioc (0:ℝ) 1 := by
  have hd : (0:ℝ) < Reference.square := by exact_mod_cast square_pos
  exact ⟨div_pos (by exact_mod_cast h.1) hd,(div_le_one hd).mpr (by exact_mod_cast h.2)⟩

theorem log_bound (h : Site p) : |log (point p)| ≤ 130 := by
  have hx : (0:ℝ) < p.1 := by exact_mod_cast h.1
  rw [abs_of_nonpos (Real.log_nonpos (point_ok h).1.le (point_ok h).2),point,
    Real.log_div hx.ne' (by exact_mod_cast square_pos.ne'),Reference.square]
  simp only [Int.cast_pow,Int.cast_ofNat]
  rw [Real.log_pow]
  push_cast
  have hh : 1 ≤ (p.1:ℝ) := by exact_mod_cast (show 1 ≤ p.1 from h.1)
  linarith only [Real.log_nonneg hh,Real.log_le_sub_one_of_pos (by norm_num : (0:ℝ) < 2)]

theorem log_ok (h : Site p) : Holds (logs p) (log (point p)) := by
  have he := FixedLog.error (e:=130) (by decide) h.1 h.2
  have hh := integer (FixedLog.fixed 130 p.1)
  have hw : Holds ((Box.int (FixedLog.fixed 130 p.1)).grow (400000*D))
      (FixedLog.prec*(-log (point p))) := by
    refine hh.grow ?_
    rw [Int.cast_mul,Int.cast_ofNat]
    exact mul_le_mul_of_nonneg_right (by simpa only [point,Reference.square,Int.cast_pow,
      Int.cast_ofNat] using he) dpos.le
  have hd : 0 < FixedLog.prec := by norm_num [FixedLog.prec]
  have hu := (hw.div hd).neg
  rw [mul_div_cancel_left₀ _ (by exact_mod_cast hd.ne' : (FixedLog.prec:ℝ) ≠ 0),neg_neg] at hu
  exact hu

theorem half_ok (h : Site p) : Holds (half p) (Real.exp (log (point p)/2)) := by
  have hh := (log_ok h).div (show (0:ℤ)<2 by decide)
  rw [Int.cast_ofNat] at hh
  exact hh.exp (by rw [abs_div]; norm_num; linarith only [log_bound h])

def rotation (N : ℕ) (p : Atom) := (↑(log (point p)/(2*N:ℝ)):ℂ)*I

theorem turn_ok (h : Site p) (hn : 0 < N) : Has (turn N p) (Complex.exp (rotation N p)) := by
  have hh := (log_ok h).div (show 0<(2:ℤ)*N by positivity)
  push_cast at hh
  have he : Has ⟨0,(logs p).div (2*N)⟩ (rotation N p) := by
    simp only [Has,rotation,Complex.mul_re,Complex.mul_im,Complex.I_re,Complex.I_im,
      Complex.ofReal_re,Complex.ofReal_im,zero_mul,mul_zero,mul_one,zero_add,add_zero,sub_zero]
    exact ⟨Enclosure.zero,hh⟩
  have hw : 1 ≤ (N:ℝ) := by exact_mod_cast hn
  refine he.exp ?_
  rw [rotation,norm_mul,Complex.norm_I,mul_one,Complex.norm_real,Real.norm_eq_abs,abs_div,
    abs_of_pos (by positivity : 0 < 2*(N:ℝ)),div_le_iff₀ (by positivity)]
  linarith only [hw,log_bound h]

end ThreeSat.Phase
