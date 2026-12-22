module
public import TrackGrams.Loop
import all TrackGrams.Loop
@[expose] public section


namespace TrackGrams
open SPA SPA.Global SPA.Global.Reference SPA.Global.PackedMap SPA.ThreeBox
set_option maxHeartbeats 600000
set_option maxRecDepth 8192

def Within (x : I) (b : ℤ) := ok x = true ∧ -b ≤ x.lo ∧ x.hi ≤ b

theorem Within.ordered {x : I} {b : ℤ} (h : Within x b) : x.lo ≤ x.hi :=
  of_decide_eq_true h.1

theorem Within.nonneg {x : I} {b : ℤ} (h : Within x b) : 0 ≤ b := by
  have := h.ordered
  unfold Within at h
  omega

theorem Within.weaken {x : I} {a b : ℤ} (h : Within x a) (ab : a ≤ b) : Within x b :=
  ⟨h.1,(neg_le_neg ab).trans h.2.1,h.2.2.trans ab⟩

theorem Within.lo {x : I} {a : ℤ} (h : Within x a) : |x.lo| ≤ a :=
  abs_le.mpr ⟨h.2.1,h.ordered.trans h.2.2⟩

theorem Within.hi {x : I} {a : ℤ} (h : Within x a) : |x.hi| ≤ a :=
  abs_le.mpr ⟨h.2.1.trans h.ordered,h.2.2⟩

theorem unitP : 0 < unit := by decide

theorem grid_encloses {x : I} (h : ok x = true) :
    (toFine (toGrid x)).lo ≤ x.lo ∧ x.hi ≤ (toFine (toGrid x)).hi := by
  have hp : (↑(2 ^ (bits-gridBits) : ℕ) : ℤ) ≠ 0 := by decide
  simp only [toGrid,h,if_true,toFine,floorShift,ceilShift,Int.shiftRight_eq_div_pow,
    Int.shiftLeft_eq,←Int.natCast_pow,neg_mul]
  exact ⟨Int.ediv_mul_le _ hp, le_neg.mpr ((Int.ediv_mul_le _ hp).trans_eq rfl)⟩

theorem grid_order {x : I} (h : ok x = true) : (toGrid x).lo ≤ (toGrid x).hi := by
  have h1 := grid_encloses h
  have h2 := h1.1.trans ((of_decide_eq_true h).trans h1.2)
  change (toGrid x).lo <<< (bits-gridBits) ≤ (toGrid x).hi <<< (bits-gridBits) at h2
  rw [Int.shiftLeft_eq, Int.shiftLeft_eq] at h2
  exact le_of_mul_le_mul_right h2 (by decide)

theorem grid_midfit {x : I} (h : ok x = true) {c e : ℤ} (hc : c = grMid (toGrid x))
    (he : grRadius (toGrid x) ≤ e) :
    (toFine ⟨c-e,c+e⟩).lo ≤ x.lo ∧ x.hi ≤ (toFine ⟨c-e,c+e⟩).hi := by
  have hh := grid_encloses h
  subst c
  simp only [toFine,Int.shiftLeft_eq] at hh ⊢
  constructor
  · apply le_trans _ hh.1
    apply Int.mul_le_mul_of_nonneg_right _ (by decide)
    simp only [grRadius,grMid,floorShift,Int.shiftRight_eq_div_pow,
      show (↑(2 ^ 1 : ℕ) : ℤ) = 2 by decide] at he ⊢
    omega
  · apply le_trans hh.2
    apply Int.mul_le_mul_of_nonneg_right _ (by decide)
    unfold grRadius at he
    omega

def maxCoeff : ℤ := unit * 2^130
def maxMid : ℤ := gridOne * 2^130

theorem maxMid_nonneg : 0 ≤ maxMid := by decide
theorem maxMid_range : maxMid + maxMid < (laneBase : ℤ) := by decide

theorem grid_midbound {x : I} (h : Within x maxCoeff) :
    -maxMid ≤ grMid (toGrid x) ∧ grMid (toGrid x) ≤ maxMid := by
  have H := grid_order h.1
  have L : -maxMid ≤ (toGrid x).lo := by
    simp only [toGrid,h.1,if_true,floorShift,Int.shiftRight_eq_div_pow]
    exact Int.le_ediv_of_mul_le (by decide) ((by decide : -maxMid * (↑(2^(bits-gridBits) : ℕ) : ℤ)
      ≤ -maxCoeff).trans h.2.1)
  have U : (toGrid x).hi ≤ maxMid := by
    simp only [toGrid,h.1,if_true,ceilShift,Int.shiftRight_eq_div_pow]
    apply neg_le.mp
    exact Int.le_ediv_of_mul_le (by decide) ((by decide : -maxMid * (↑(2^(bits-gridBits) : ℕ) : ℤ)
      ≤ -maxCoeff).trans (neg_le_neg h.2.2))
  simp only [grMid,floorShift,Int.shiftRight_eq_div_pow,
    show (↑(2 ^ 1 : ℕ) : ℤ) = 2 by decide]
  omega

end TrackGrams
