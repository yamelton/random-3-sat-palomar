module
public import SPAnalysis.CheckedExpNeg
import all SPAnalysis.CheckedExpNeg
public import EndpointAudit.MarkGuards
import all EndpointAudit.MarkGuards
@[expose] public section


namespace TrackQuadrature
open SPA
set_option maxHeartbeats 800000
set_option maxRecDepth 8192
set_option exponentiation.threshold 512


/-- Nonnegative intervals. All endpoints here are integers with scale 2^384. -/
structure Pos (x : I) : Prop where
  good : ok x = true
  nn : 0 ≤ x.lo

theorem unitLarge : 10^12 ≤ unit := by decide
theorem up : 0 < unit := I.int_unit_pos

theorem valid {x : I} (h : ok x = true) : x.lo ≤ x.hi := of_decide_eq_true h

theorem present {x : I} (h : ok x = true) : x.Contains x.lower := by
  refine ⟨le_rfl,div_le_div_of_nonneg_right ?_ I.unit_pos.le⟩
  exact_mod_cast valid h

theorem validMul {x y : I} (hx : ok x = true) (hy : ok y = true) :
    ok (mul x y) = true := I.valid_of_contains (I.contains_mul (present hx) (present hy))
theorem validAdd {x y : I} (hx : ok x = true) (hy : ok y = true) :
    ok (add x y) = true := I.valid_of_contains (I.contains_add (present hx) (present hy))
theorem validSub {x y : I} (hx : ok x = true) (hy : ok y = true) :
    ok (sub x y) = true := I.valid_of_contains (I.contains_sub (present hx) (present hy))
theorem validScale {x : I} (hx : ok x = true) (n : ℕ) :
    ok (scale x n) = true := I.valid_of_contains (I.contains_scale (present hx) n)
theorem validPow {x : I} (hx : ok x = true) (n : ℕ) :
    ok (powI x n) = true := I.valid_of_contains (I.contains_powI (present hx) n)

theorem ceil_le {a b k : ℤ} (hb : 0 < b) (h : a ≤ k*b) : ceilDiv a b ≤ k := by
  change -((-a)/b) ≤ k
  apply neg_le.mp
  apply Int.le_ediv_of_mul_le hb
  rw [neg_mul,neg_le_neg_iff]
  exact h

theorem floor_gt {a b : ℤ} (hb : 0 < b) : a - b < a / b * b := by
  rw [mul_comm]
  have h := Int.mul_ediv_add_emod a b
  have hh := Int.emod_lt_of_pos a hb
  omega

theorem ceil_lt {a b : ℤ} (hb : 0 < b) : ceilDiv a b * b < a + b := by
  unfold ceilDiv
  rw [neg_mul]
  have h := floor_gt (a := -a) hb
  omega

namespace Pos
variable {x y : I}
theorem hi (h : Pos x) : 0 ≤ x.hi := h.nn.trans (valid h.good)
theorem mul_eq (hx : Pos x) (hy : Pos y) :
    mul x y = ⟨x.lo*y.lo/unit,ceilDiv (x.hi*y.hi) unit⟩ := by
  simp [mul,hx.good,hy.good,hx.nn,hy.nn]

theorem times (hx : Pos x) (hy : Pos y) : Pos (mul x y) := by
  refine ⟨validMul hx.good hy.good,?_⟩
  rw [mul_eq hx hy]
  exact Int.ediv_nonneg (Int.mul_nonneg hx.nn hy.nn) up.le

theorem top (hx : Pos x) (hy : Pos y) {b : ℤ} (h : x.hi*y.hi ≤ b*unit) :
    (mul x y).hi ≤ b := by
  rw [mul_eq hx hy]
  exact ceil_le up h

theorem plus (hx : Pos x) (hy : Pos y) : Pos (add x y) := by
  refine ⟨validAdd hx.good hy.good,?_⟩
  rw [add,hx.good,hy.good]
  exact add_nonneg hx.nn hy.nn

theorem «over» (hx : Pos x) {n : ℕ} (hn : 0 < n) :
    Pos (overNat x n) ∧ (overNat x n).hi ≤ x.hi := by
  have hv := I.valid_of_contains (I.contains_overNat (present hx.good) hn)
  refine ⟨⟨hv,?_⟩,?_⟩
  · rw [overNat,hx.good,decide_eq_true hn]
    exact Int.ediv_nonneg hx.nn (Int.natCast_nonneg _)
  · rw [overNat,hx.good,decide_eq_true hn]
    exact ceil_le (by omega : (0:ℤ)<n) (le_mul_of_one_le_right hx.hi (by omega))

theorem inv (hx : ok x = true) (h : 0 < x.lo) : Pos (recipPos x) := by
  refine ⟨I.valid_of_contains (I.contains_recipPos (present hx) h),?_⟩
  rw [recipPos,hx,decide_eq_true h]
  exact Int.ediv_nonneg (sq_nonneg _) (h.le.trans (valid hx))

theorem inv_le (hx : ok x = true) (h : 0 < x.lo) {k : ℤ}
    (hk : unit^2 ≤ k*x.lo) : (recipPos x).hi ≤ k := by
  rw [recipPos,hx,decide_eq_true h]
  exact ceil_le h hk

theorem init : Pos one := ⟨by decide,by decide⟩
theorem z : Pos zero := ⟨by decide,by decide⟩
end Pos
end TrackQuadrature
