module
public import TrackTint.Bounds
import all TrackTint.Bounds
public import TrackTint.Panel
import all TrackTint.Panel
public import SatPrice
import all SatPrice
@[expose] public section


/-!
The budget in the phase table is an additive change of the radius.
Keep its exact contribution to the upper endpoint. Treating it as
uncertainty would lose the final integer after rounding the exponential.
-/
namespace TrackTint
open ThreeSat ThreeSat.Enclosure TrackPower TrackStability
set_option maxHeartbeats 1500000
set_option maxRecDepth 8192

private def low (c u : ℤ) :=
  Phase.rateBox.mid*(c-tol)/D + (Phase.rateBox.mid*u/D+2)
private def high (c u : ℤ) :=
  Phase.rateBox.mid*(c+tol)/D +
  ((Phase.rateBox.mid*(tol+u)+Phase.rateBox.err*(mag c+tol+u))/D+2)

theorem level_ends {x : Box} {z u : ℤ} (h : Approx x z) (hu : 0 ≤ u) :
    let c := z*H - D
    let v := Phase.rateBox * (x.grow u - 1)
    low c u ≤ v.hi ∧ v.hi ≤ high c u := by
  have hd : 0 < D := by decide +kernel
  have hr : 0 ≤ Phase.rateBox.mid := by decide +kernel
  have he : 0 ≤ Phase.rateBox.err := by decide +kernel
  let c := z*H-D
  let y := x.grow u - 1
  have hc : |y.mid-c| + x.err ≤ tol := by
    change |x.mid + -(1*D) - (z*H-D)| + x.err ≤ _
    rw [one_mul,← sub_eq_add_neg,sub_sub_sub_cancel_right]
    exact h.delta
  have hy : y.err = x.err+u := by
    change x.err+u+0=x.err+u
    rw [add_zero]
  have tr := abs_add_le (y.mid-c) c
  rw [sub_add_cancel] at tr
  have hm := abs_le.mp (le_sub_iff_add_le.mpr hc)
  have hx := h.err
  have hs : y.size ≤ mag c+tol+u := by
    rw [Box.size,mag_abs,mag_abs,hy]
    omega
  have hs0 : 0 ≤ y.size := by
    rw [Box.size,mag_abs,hy]
    exact add_nonneg (abs_nonneg _) (add_nonneg hx hu)
  change low c u ≤ Phase.rateBox.mid*y.mid/D +
      ((mag Phase.rateBox.mid*y.err + Phase.rateBox.err*y.size)/D+2) ∧
    Phase.rateBox.mid*y.mid/D +
      ((mag Phase.rateBox.mid*y.err + Phase.rateBox.err*y.size)/D+2) ≤ high c u
  rw [mag_abs,abs_of_nonneg hr]
  constructor
  · refine add_le_add (Int.ediv_le_ediv hd (mul_le_mul_of_nonneg_left (by omega) hr))
      (add_le_add (Int.ediv_le_ediv hd ?_) (le_refl _))
    exact (mul_le_mul_of_nonneg_left (by omega) hr).trans
      (le_add_of_nonneg_right (mul_nonneg he hs0))
  · refine add_le_add (Int.ediv_le_ediv hd (mul_le_mul_of_nonneg_left (by omega) hr))
      (add_le_add (Int.ediv_le_ediv hd ?_) (le_refl _))
    exact add_le_add (mul_le_mul_of_nonneg_left (by omega) hr) (mul_le_mul_of_nonneg_left hs he)

def clamp (v : ℤ) := max (-26*D) (min 0 v)
def enclosure (z u : ℤ) : B :=
  let c := z*H - D
  let a := clamp (low c u)
  let b := clamp (high c u)
  ⟨.int a,(b-a).toNat⟩

theorem clamp_encl {x : Box} {z u : ℤ} (h : Approx x z) (hu : 0 ≤ u) :
    Encl (Box.mk (clamp (Phase.rateBox * (x.grow u - 1)).hi) 0) (enclosure z u) := by
  have hh := level_ends h hu
  dsimp only at hh
  refine ⟨le_refl _,?_⟩
  simp only [enclosure,B.val,Z.val_int,clamp]
  rw [add_zero,abs_le]
  omega

def cutoff (v : ℤ) := min Discount.unit (Discount.unit*v/D + 1)

theorem cutoff_mono {u v : ℤ} (h : u ≤ v) : cutoff u ≤ cutoff v := by
  exact min_le_min le_rfl (add_le_add (Int.ediv_le_ediv (by decide +kernel)
    (mul_le_mul_of_nonneg_left h (by decide +kernel))) le_rfl)

def endpoints (z u : ℤ) : ℤ × ℤ :=
  let b := Encl.expB (enclosure z u)
  (cutoff b.val.lo,cutoff b.val.hi)

theorem price_ends {x : Box} {z u : ℤ} (h : Approx x z) (hu : 0 ≤ u) :
    let p := Discount.above (Phase.rateBox * (x.grow u - 1))
    (endpoints z u).1 ≤ p ∧ p ≤ (endpoints z u).2 := by
  have hh := (clamp_encl h hu).exp.ends
  exact ⟨cutoff_mono hh.1,cutoff_mono hh.2⟩

end TrackTint
