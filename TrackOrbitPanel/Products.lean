module
public import TrackOrbitPanel.Range
import all TrackOrbitPanel.Range
@[expose] public section


/-! Exact outward rounding, including all endpoint sign cases. -/
namespace OrbitPanel
open SPA SPA.Global

set_option maxHeartbeats 600000
set_option maxRecDepth 8192

namespace Z

theorem floor_fine (x : Z) : (x.floor 384).val=x.val / unit := by
  rw [val_floor,floorShift,Int.shiftRight_eq_div_pow]
  rfl
theorem ceil_fine (x : Z) : (x.ceil 384).val=ceilDiv x.val unit := by
  rw [val_ceil,ceilShift,Int.shiftRight_eq_div_pow]
  rfl

end Z

namespace R

def raw (a b : R) : R :=
  bif a.l.ge0 then
    bif b.l.ge0 then ⟨a.l.mul b.l,a.h.mul b.h⟩
    else bif b.h.neg.ge0 then ⟨a.h.mul b.l,a.l.mul b.h⟩
    else ⟨a.h.mul b.l,a.h.mul b.h⟩
  else bif a.h.neg.ge0 then
    bif b.l.ge0 then ⟨a.l.mul b.h,a.h.mul b.l⟩
    else bif b.h.neg.ge0 then ⟨a.h.mul b.h,a.l.mul b.l⟩
    else ⟨a.l.mul b.h,a.l.mul b.l⟩
  else bif b.l.ge0 then ⟨a.l.mul b.h,a.h.mul b.h⟩
  else bif b.h.neg.ge0 then ⟨a.h.mul b.l,a.l.mul b.l⟩
  else ⟨(a.l.mul b.h).lower (a.h.mul b.l),(a.l.mul b.l).upper (a.h.mul b.h)⟩

def mul (a b : R) : R :=
  bif !(a.good && b.good) then bad
  else
    let x := a.raw b
    ⟨x.l.floor 384,x.h.ceil 384⟩

def reciprocal (a : R) : R :=
  bif a.good && (Z.pos 0).lt a.l then
    let w := Z.pos (Nat.pow 2 768)
    ⟨w.downDiv a.h.nat,w.upDiv a.l.nat⟩
  else bad

def abs (a : R) : R :=
  bif !a.good then bad
  else bif a.l.ge0 then a
  else bif a.h.neg.ge0 then a.neg
  else ⟨Z.pos 0,a.l.neg.upper a.h⟩

def pow (a : R) (n : ℕ) : R :=
  bif Nat.beq n 1 then one.mul a
  else bif Nat.beq n 2 then one.mul (a.mul a)
  else (one.mul a).mul (a.mul a)

@[simp] theorem mul_eq (a b : R) : (a.mul b).asI=SPA.mul a.asI b.asI := by
  simp only [mul,SPA.mul,good_eq,Bool.cond_eq_ite]
  split
  · exact asI_bad
  · simp only [raw,asI,Bool.cond_eq_ite,Z.ge0_true,Z.val_neg,neg_nonneg,ge_iff_le]
    split_ifs <;> simp_all only [if_true,if_false,Z.floor_fine,Z.ceil_fine,Z.val_mul,Z.val_upper,Z.val_lower] <;> contradiction

@[simp] theorem reciprocal_eq (a : R) : a.reciprocal.asI=recipPos a.asI := by
  simp only [reciprocal,recipPos,Bool.cond_eq_ite,good_eq,Bool.and_eq_true,Z.lt_true,Z.val_pos,
    Nat.cast_zero,decide_eq_true_eq]
  change (if ok a.asI=true ∧ 0<a.l.val then _ else _ : R).asI =
    (if ok a.asI=true ∧ 0<a.l.val then _ else _)
  split
  · next h =>
      have q : a.l.val ≤ a.h.val := of_decide_eq_true h.1
      have l : 0 < a.l.nat := by rw [Z.nat_eq]; omega
      have u : 0 < a.h.nat := by rw [Z.nat_eq]; omega
      have W : ((Nat.pow 2 768:ℕ):ℤ)=unit^2 := by decide
      simp only [asI_mk,Z.downDiv_val _ u,Z.upDiv_val _ l,Z.val_pos,W]
      simp only [Z.nat_eq,Int.toNat_of_nonneg h.2.le,Int.toNat_of_nonneg (h.2.le.trans q)]
      rfl
  · exact asI_bad

@[simp] theorem abs_eq (a : R) : a.abs.asI=absI a.asI := by
  simp only [abs,absI,good_eq,Bool.cond_eq_ite,Z.ge0_true,Z.val_neg,neg_nonneg,ge_iff_le]
  split
  · exact asI_bad
  · simp only [asI]
    split_ifs <;> simp_all only [Z.val_neg,Z.val_pos,Z.val_upper,Nat.cast_zero,neg,SPA.neg,if_true,if_false]

@[simp] theorem pow_eq (a : R) {n : ℕ} (h : 0<n) (t : n≤3) :
    (a.pow n).asI=powI a.asI n := by
  rcases (by omega : n=1 ∨ n=2 ∨ n=3) with rfl|rfl|rfl
  · simp [pow,powI,Bool.cond_eq_ite,Nat.beq_eq,Std.Legacy.Range.forIn_eq_forIn_range',Std.Legacy.Range.size,
      show Nat.log2 1=0 by decide,List.range'_succ,List.forIn_cons]
  · simp [pow,powI,Bool.cond_eq_ite,Nat.beq_eq,Std.Legacy.Range.forIn_eq_forIn_range',Std.Legacy.Range.size,
      Nat.log2_two,List.range'_succ,List.forIn_cons]
  · simp [pow,powI,Bool.cond_eq_ite,Nat.beq_eq,Std.Legacy.Range.forIn_eq_forIn_range',Std.Legacy.Range.size,
      show Nat.log2 3=1 by decide,List.range'_succ,List.forIn_cons]

end R
end OrbitPanel

