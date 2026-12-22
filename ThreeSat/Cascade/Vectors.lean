module
public import ThreeSat.Cascade.Low
import all ThreeSat.Cascade.Low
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


def plane (z : ℕ → ℂ) (i : ℕ) :=
  if i%2=0 then (z (i/2)).re else (z (i/2)).im

def smallVec (A : Chart) (u : Mat) (k : ℕ) := plane (columnAt A u k)
def largeVec (A : Chart) (u : Mat) (v : Big) (k : ℕ) (i : ℕ) :=
  plane (columnAt A u k) (small+i) / radius v (first+i/2)

theorem plane_even (z : ℕ → ℂ) (i : ℕ) : plane z (2*i) = (z i).re := by
  simp [plane]
theorem plane_odd (z : ℕ → ℂ) (i : ℕ) : plane z (2*i+1) = (z i).im := by
  rw [plane,Nat.mul_add_mod,Nat.mul_add_div (by decide : 2>0)]
  simp

theorem mixed_even (B : Chart) (l i : ℕ) : coeff B (2*i) l = part (beam B l).re i := by
  simp [coeff,signed,lift,Radar.part]
theorem mixed_odd (B : Chart) (l i : ℕ) : coeff B (2*i+1) l = -part (beam B l).im i := by
  rw [coeff,signed,Nat.mul_add_mod,Nat.mul_add_div (by decide : 2>0)]
  simp [lift,Radar.part,neg_div]

theorem complete (A B : Chart) (u : Mat) (k l : ℕ) :
    U A B u k l = ∑ i ∈ range (2*right.size), coeff B i l * smallVec A u k i := by
  rw [by_line,even_sum]
  refine sum_congr rfl fun j _ => ?_
  rw [mixed_even,mixed_odd,smallVec,plane_even,plane_odd]
  simp only [Complex.mul_re,Radar.matrix]
  ring

theorem two_blocks {v : Big} (hv : Sizes right.size v) (A B : Chart) (u : Mat) (k l : ℕ) :
    U A B u k l =
      applyT small (initial B) (smallVec A u k) l +
      applyT (more right.size) (rest B v) (largeVec A u v k) l := by
  have he : 2*right.size = small + more right.size := by
    have := hv.lower; unfold small more; omega
  rw [complete,he,sum_range_add]
  refine congrArg (fun y : ℝ => applyT small (initial B) (smallVec A u k) l + y)
    (sum_congr rfl fun i hi => ?_)
  have hu : i/2 < right.size-first := by
    have := mem_range.mp hi; unfold more at this; omega
  rw [rest,largeVec,mul_assoc,mul_div_cancel₀ _ (hv.pos _ hu).ne']
  rfl

theorem large_length (A : Chart) (u : Mat) (v : Big) (k : ℕ) :
    len (more right.size) (largeVec A u v k) =
      ∑ j ∈ range (right.size-first),
        ‖columnAt A u k (first+j)‖^2 / radius v (first+j)^2 := by
  rw [len,more,even_sum]
  refine sum_congr rfl fun j _ => ?_
  rw [largeVec,largeVec,show small+2*j=2*(first+j) by unfold small; ring,
    show small+(2*j+1)=2*(first+j)+1 by unfold small; ring,
    plane_even,plane_odd,show 2*j/2=j by omega,show (2*j+1)/2=j by omega,div_pow,div_pow,
    ← add_div,Complex.sq_norm,Complex.normSq_apply,sq,sq]

end ThreeSat.Cascade
