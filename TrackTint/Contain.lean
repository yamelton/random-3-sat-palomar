module
public import TrackTint.Matrix
import all TrackTint.Matrix
public import TrackTint.Level
import all TrackTint.Level
@[expose] public section


/-! The 64-bit inner products locate both endpoints of each computed
ball inside the proposed interval from SatShade. -/
noncomputable section
namespace TrackTint
open ThreeSat ThreeSat.Enclosure TrackPower TrackStability

def encloses (x : B) (v : Z) :=
  Nat.ble ((x.c.add (v.smul H).minus).mag + tol) x.e

theorem encloses_sound {x : B} {v : Z} {y : Box} (h : encloses x v = true) (hy : Approx y v.val) :
    x.val.lo ≤ y.lo ∧ y.hi ≤ x.val.hi := by
  rw [encloses,Nat.ble_eq] at h
  have he := Int.ofNat_le.mpr h
  simp only [Int.natCast_add,Z.val_mag,Z.val_add,Z.val_minus,Z.val_smul,
    ← sub_eq_add_neg] at he
  have h₁ := abs_le.mp (le_sub_iff_add_le.mpr he)
  have h₂ := abs_le.mp (le_sub_iff_add_le.mpr hy.delta)
  simp only [Box.lo,Box.hi,B.val]
  omega

def paidCell (r t : ℕ → ℕ) (j k : ℕ) :=
  encloses (ball (digit j k)) (dot (r j) (t k))

theorem sufficient (r t : ℕ → ℕ)
    (hx : ∀ j < 81, RealRow j (r j))
    (hy : ∀ k < 729, ImagRow 14 k (t k))
    (h : Matrix (paidCell r t) 729 81) :
    decide (Tint.paid Tint.shade (Reference.marks Reference.atoms) = true) = true := by
  apply decide_eq_true
  simp only [Tint.paid,Packet.rangeAll,List.all_eq_true,List.mem_range,decide_eq_true_eq]
  intro j hj k hk
  have ha := approx_panel hj hk (hx j hj) (hy k hk)
  rw [← entry_eq hj hk]
  exact encloses_sound (h j hj k hk) ha

end TrackTint
