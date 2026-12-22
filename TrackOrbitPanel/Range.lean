module
public import TrackOrbitPanel.Word
import all TrackOrbitPanel.Word
@[expose] public section


/-! Operators on signed integer endpoints for the fine and coarse grids. -/
namespace OrbitPanel
open SPA SPA.Global SPA.ThreeBox

set_option maxHeartbeats 600000
set_option maxRecDepth 8192

namespace Z

def downDiv (x : Z) (d : ℕ) : Z :=
  ⟨Nat.div x.nat d,Nat.div (Nat.add x.debt (Nat.sub d 1)) d⟩
def upDiv (x : Z) (d : ℕ) : Z := (x.neg.downDiv d).neg
def shl (x : Z) (d : ℕ) : Z := ⟨Nat.shiftLeft x.p d,Nat.shiftLeft x.n d⟩

private theorem roundDiv (n : ℕ) {d : ℕ} (h : 0<d) :
    (↑((n+(d-1))/d):ℤ) = -((- (n:ℤ))/d) := by
  cases n with
  | zero => simp [Nat.div_eq_of_lt (by omega : d-1 < d)]
  | succ n =>
    rw [show n+1+(d-1)=n+d by omega,Nat.add_div_right n h,
      show -((↑(n+1:ℕ)):ℤ) = Int.negSucc n by omega,
      Int.negSucc_ediv _ (by omega : (0:ℤ)<d),neg_neg]
    rw [Int.natCast_add,Int.natCast_ediv,Int.natCast_one]
    rfl

theorem downDiv_val (x : Z) {d : ℕ} (h : 0<d) : (x.downDiv d).val=x.val/d := by
  change ((↑(x.nat / d)):ℤ) - ↑((x.debt+(d-1))/d) = _
  rw [nat_eq,debt_eq,roundDiv _ h,Int.natCast_ediv]
  by_cases e : 0≤x.val
  · rw [show (-x.val).toNat = 0 by omega,Int.toNat_of_nonneg e]
    simp
  · rw [show x.val.toNat = 0 by omega,Int.toNat_of_nonneg (by omega : 0≤ -x.val)]
    simp

theorem upDiv_val (x : Z) {d : ℕ} (h : 0<d) : (x.upDiv d).val=ceilDiv x.val d := by
  rw [upDiv,val_neg,downDiv_val _ h,val_neg,ceilDiv]

@[simp] theorem shl_val (x : Z) (d : ℕ) : (x.shl d).val=x.val <<< d := by
  change ((↑(x.p <<< d)):ℤ) - ↑(x.n <<< d) = _
  simp [Int.shiftLeft_eq,val,sub_mul]

end Z

structure R where
  l : Z
  h : Z
  deriving Inhabited, Repr

namespace R

def asI (a : R) : I := ⟨a.l.val,a.h.val⟩
def asG (a : R) : Grid := ⟨a.l.val,a.h.val⟩
def ofI (a : I) : R := ⟨Z.reprInt a.lo,Z.reprInt a.hi⟩
def ofG (a : Grid) : R := ⟨Z.reprInt a.lo,Z.reprInt a.hi⟩
def positive (l h : ℕ) : R := ⟨Z.pos l,Z.pos h⟩
def point (x : Z) : R := ⟨x,x⟩
def bad : R := positive 1 0
def zero : R := positive 0 0
def one : R := point (Z.pos (Nat.pow 2 384))
def good (a : R) := a.l.le a.h
def top (a : R) : R := bif a.good then point a.h else bad
def bottom (a : R) : R := bif a.good then point a.l else bad
def neg (a : R) : R := ⟨a.h.neg,a.l.neg⟩
def add (a b : R) : R :=
  bif a.good && b.good then ⟨a.l.add b.l,a.h.add b.h⟩ else bad
def sub (a b : R) : R := a.add b.neg
def scale (a : R) (n : ℕ) : R :=
  bif a.good then ⟨a.l.times n,a.h.times n⟩ else bad
def «over» (a : R) (n : ℕ) : R :=
  bif a.good && Nat.ble 1 n then ⟨a.l.downDiv n,a.h.upDiv n⟩ else bad
def larger (a b : R) : R :=
  bif a.good && b.good then ⟨a.l.upper b.l,a.h.upper b.h⟩ else bad
def clamp (a : R) (l h : Z) : R :=
  bif a.good then ⟨l.upper a.l,h.lower a.h⟩ else bad
def below (a b : R) : Bool := a.good && b.good && a.h.lt b.l

def grid (a : R) : R :=
  bif a.good then ⟨a.l.floor 324,a.h.ceil 324⟩ else bad
def fine (a : R) : R := ⟨a.l.shl 324,a.h.shl 324⟩
def center (a : R) := (a.l.add a.h).floor 1
def rad (a : R) := a.h.sub a.center
def mag (a : R) := a.l.neg.upper a.h
def times (a : R) (z : Z) : R := ⟨(a.l.mul z).floor 60,(a.h.mul z).ceil 60⟩
def timesN (a : R) (n : ℕ) : R := ⟨(a.l.times n).floor 60,(a.h.times n).ceil 60⟩

@[simp] theorem ofI_eq (a : I) : (ofI a).asI=a := by simp [ofI,asI]
@[simp] theorem ofG_eq (a : Grid) : (ofG a).asG=a := by simp [ofG,asG]
@[simp] theorem asI_mk (l h : Z) : asI ⟨l,h⟩ = ⟨l.val,h.val⟩ := rfl
@[simp] theorem asG_mk (l h : Z) : asG ⟨l,h⟩ = ⟨l.val,h.val⟩ := rfl
@[simp] theorem asI_point (x : Z) : (point x).asI=⟨x.val,x.val⟩ := rfl
@[simp] theorem asI_bad : bad.asI=invalid := by simp [bad,positive,invalid]
@[simp] theorem asG_bad : bad.asG=⟨1,0⟩ := by simp [bad,positive]
@[simp] theorem asI_one : one.asI=SPA.one := by
  simp only [one,asI_point,Z.val_pos]
  norm_num [SPA.one,whole,unit,bits,show Nat.pow 2 384=2^384 by rfl]
@[simp] theorem asI_zero : zero.asI=SPA.zero := by simp [zero,positive,SPA.zero,whole]
theorem good_eq (a : R) : a.good=ok a.asI := by
  apply Bool.eq_iff_iff.mpr
  rw [good,Z.le_true,ok,decide_eq_true_eq]
  rfl
@[simp] theorem top_eq (a : R) : a.top.asI=upperPt a.asI := by
  simp only [top,good_eq,Bool.cond_eq_ite,upperPt]
  split
  · simp [asI,point]
  · exact asI_bad
@[simp] theorem bottom_eq (a : R) : a.bottom.asI=lowerPt a.asI := by
  simp only [bottom,good_eq,Bool.cond_eq_ite,lowerPt]
  split
  · simp [asI,point]
  · exact asI_bad
@[simp] theorem neg_eq (a : R) : a.neg.asI=SPA.neg a.asI := by
  simp [neg,SPA.neg,asI]
@[simp] theorem add_eq (a b : R) : (a.add b).asI=SPA.add a.asI b.asI := by
  simp only [add,good_eq,Bool.cond_eq_ite,SPA.add]
  split
  · simp [asI,point]
  · exact asI_bad
@[simp] theorem sub_eq (a b : R) : (a.sub b).asI=SPA.sub a.asI b.asI := by
  rw [sub,add_eq,neg_eq,SPA.sub]
@[simp] theorem scale_eq (a : R) (n : ℕ) : (a.scale n).asI=SPA.scale a.asI n := by
  simp only [scale,good_eq,Bool.cond_eq_ite,SPA.scale]
  split
  · simp [asI,point]
  · exact asI_bad
@[simp] theorem over_eq (a : R) (n : ℕ) : (a.over n).asI=overNat a.asI n := by
  have en : Nat.ble 1 n=decide (n>0) := by
    apply Bool.eq_iff_iff.mpr
    rw [Nat.ble_eq,decide_eq_true_eq]
    omega
  simp only [R.over,good_eq,Bool.cond_eq_ite,en,overNat]
  split
  · next h =>
      have t := of_decide_eq_true (Bool.and_eq_true_iff.mp h).2
      simp [asI,Z.downDiv_val _ t,Z.upDiv_val _ t]
  · exact asI_bad
@[simp] theorem larger_eq (a b : R) : (a.larger b).asI=maxI a.asI b.asI := by
  simp only [larger,good_eq,Bool.cond_eq_ite,maxI]
  split
  · simp [asI,point]
  · exact asI_bad
@[simp] theorem clamp_eq (a : R) (l h : Z) : (a.clamp l h).asI=cap a.asI l.val h.val := by
  simp only [clamp,good_eq,Bool.cond_eq_ite,cap]
  split
  · simp [asI,point]
  · exact asI_bad
theorem below_eq (a b : R) : a.below b = SPA.below a.asI b.asI := by
  apply Bool.eq_iff_iff.mpr
  simp only [below,SPA.below,good_eq,Bool.and_eq_true,Z.lt_true,decide_eq_true_eq]
  rfl
@[simp] theorem grid_eq (a : R) : a.grid.asG=toGrid a.asI := by
  simp only [grid,good_eq,Bool.cond_eq_ite,toGrid]
  split
  · simp [asI,bits,gridBits]
  · exact asG_bad
@[simp] theorem fine_eq (a : R) : a.fine.asI=toFine a.asG := by simp [fine,asG,toFine,bits,gridBits]
@[simp] theorem center_eq (a : R) : a.center.val=grMid a.asG := by
  simp [center,asG,grMid]
@[simp] theorem rad_eq (a : R) : a.rad.val=grRadius a.asG := by
  simp [rad,grRadius,asG]
@[simp] theorem mag_eq (a : R) : a.mag.val=grAbs a.asG := by
  simp [mag,grAbs,asG]
@[simp] theorem times_eq (a : R) (z : Z) : (a.times z).asG=grTimesNonneg a.asG z.val := by
  simp [times,grTimesNonneg,asG,downProduct,upProduct,gridBits]
@[simp] theorem timesN_eq (a : R) (n : ℕ) : (a.timesN n).asG=grTimesNonneg a.asG n := by
  simp [timesN,grTimesNonneg,asG,downProduct,upProduct,gridBits]

end R
end OrbitPanel
