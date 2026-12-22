module
public import ThreeSat.Weights.Samples
import all ThreeSat.Weights.Samples
@[expose] public section


/-! The two weighted recurrences use the same complex polynomial. -/
open MeasureTheory Set Real Finset Filter ThreeSat.Stability ThreeSat.Info
open scoped ComplexConjugate NNReal Classical Topology
noncomputable section

namespace ThreeSat.Weights

open ThreeSat.Tree ThreeSat.Thin ThreeSat.Extremum ThreeSat.Mellin

open Complex (I)

open ThreeSat.Spectrum ThreeSat.Mesh

open ThreeSat.Enclosure
set_option exponentiation.threshold 1024


theorem col_ok {z : ℂ} {a : CBox} (h : Has a z) (m : ℕ) :
    Has (col a m) (Binomial.coeff z m) := by
  induction m with
  | zero => exact c_one
  | succ m ih =>
    have hh : Has ⟨Box.int m,0⟩ (m:ℂ) := by
      exact ⟨by simpa using integer m,by simp [Enclosure.zero]⟩
    have hu := (((hh.sub h).mul ih).div (show 0<(m:ℤ)+1 by positivity))
    rw [Int.cast_add,Int.cast_natCast,Int.cast_one,mul_comm] at hu
    exact hu

def basis (a : Bool) (N : ℕ) (p : Key) (m : ℕ) :=
  if a then Binomial.front m (rowS N p) else Binomial.rear m (rowT N p)

theorem values_ok {N : ℕ} (hn : 0 < N) (a : Bool) (p : Key) (m : ℕ) :
    Has (values a N p m) (basis a N p m) := by
  cases a
  · have hh : Has (node false N p) (rowT N p).val := by
      refine ⟨?_,freq_ok hn _⟩
      change Holds (base _-1) (((p.1:ℝ)-1)/2)
      rw [show ((p.1:ℝ)-1)/2 = ab p.1-1 by unfold ab; ring]
      exact (base_ok p.1).sub Enclosure.one
    exact col_ok hh m
  have hh : Has (node true N p) (rowS N p).val := ⟨base_ok p.1,freq_ok hn _⟩
  exact col_ok hh (m+2)

end ThreeSat.Weights

