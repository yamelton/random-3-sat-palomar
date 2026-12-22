module
public import TrackOrbitPanel.Digital
import all TrackOrbitPanel.Digital
@[expose] public section


/-! Fast exact evaluation of one damping node and the remainder terms. -/
namespace OrbitPanel
open SPA SPA.Global
set_option maxHeartbeats 600000
set_option maxRecDepth 8192

def Z.up (x y : Z) := (x.mul y).ceil 60
def Z.down (x y : Z) := (x.mul y).floor 60

@[simp] theorem Z.up_eq (x y : Z) : (x.up y).val=upProduct x.val y.val := by
  rw [Z.up,Z.val_ceil,Z.val_mul]
  rfl
@[simp] theorem Z.down_eq (x y : Z) : (x.down y).val=downProduct x.val y.val := by
  rw [Z.down,Z.val_floor,Z.val_mul]
  rfl

structure Node where
  center : Z
  linear : Z
  density : Z
  error : Z
  top : Z
  deriving Inhabited, Repr

def Node.read (d : Node) : DampingInput :=
  ⟨d.center.val,d.linear.val,d.density.val,d.error.val,d.top.val⟩

def twiceG := Z.pos 2305843009213693952
theorem twice_eq : twiceG.val=2*gridOne := by decide

def evalNode (e : Digits) (x : R) (head other q dq : Z) : Node :=
  let mag := head.add other
  let b := x.times q
  let radius := (q.up mag).add (dq.up (twiceG.lower (x.mag.add mag)))
  let total := e.damp ⟨b.l.sub radius,b.h.add radius⟩
  let value := e.damp b
  let p := value.center
  bif b.h.neg.ge0 && (radius.times 5).lt twiceG then
    let mixed := (q.up other).add (dq.up mag)
    let rem := (total.h.up (radius.up radius)).ceil 1
    let den := x.times p
    let err := (((value.rad.up ((Z.pos G).add radius)).add rem).add (p.up mixed)).add
      (dq.up den.rad)
    ⟨p,p,den.center,err,total.h⟩
  else ⟨p,Z.pos 0,Z.pos 0,(p.sub total.l).upper (total.h.sub p),total.h⟩

theorem node_eq {e : Digits} (h : e.Exact) (x : R) (head other q dq : Z) :
    (evalNode e x head other q dq).read = orbitDamping x.asG head.val other.val q.val dq.val := by
  have gl (v : R) : v.l.val=v.asG.lo := rfl
  have gh (v : R) : v.h.val=v.asG.hi := rfl
  simp only [evalNode,orbitDamping,Bool.cond_eq_ite,Bool.and_eq_true,decide_eq_true_eq,
    Z.ge0_true,Z.val_neg,neg_nonneg,Z.lt_true,Z.val_times,Nat.cast_ofNat,Z.val_add,
    Z.up_eq,Z.val_lower,twice_eq,R.mag_eq]
  rw [gh (x.times q),R.times_eq]
  split <;>
    simp only [Node.read,Z.val_pos,Nat.cast_zero,Z.val_add,Z.val_sub,Z.val_upper,Z.val_ceil,
      Z.up_eq,R.rad_eq,R.center_eq,cast_G,R.times_eq,Digits.damp_eq h,
      show ∀ v, (e.damp v).h.val=(gridDamp v.asG).hi from fun v => congrArg Grid.hi (Digits.damp_eq h v),
      show ∀ v, (e.damp v).l.val=(gridDamp v.asG).lo from fun v => congrArg Grid.lo (Digits.damp_eq h v),
      R.asG_mk,gl (x.times q),gh (x.times q),Z.val_lower,twice_eq,R.mag_eq] <;> rfl

end OrbitPanel
