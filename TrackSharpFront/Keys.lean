module
public import TrackMidpoint.FrontChecks
import all TrackMidpoint.FrontChecks
public meta import TrackMidpoint.FrontChecks
public import TrackBatch.Index
import all TrackBatch.Index
public meta import TrackBatch.Index
@[expose] public section


/-! A logarithmic lookup of the exact front chart keys and weights.
All evaluation of the upper mass is by natural number arithmetic. -/
namespace TrackSharpFront
open ThreeSat Packet Radar TrackMidpoint TrackBatch
set_option Elab.async false
set_option maxHeartbeats 0
set_option maxRecDepth 65536
set_option exponentiation.threshold 1024

def rows : Lean.CoreM (Array Item) := do
  return (← Build.strings false).flatMap (Build.headers false)

private partial def branch (xs : Array Item) (lo len : Nat) : Lean.CoreM Lean.Expr := do
  if len == 0 then throwError "empty input"
  if len == 1 then
    let some x := xs[lo]? | throwError "missing front entry {lo}"
    return Lean.mkApp2 (Lean.mkConst ``Index.fixed) Build.itemType (Build.itemExpr x)
  let m := len/2
  let a ← branch xs lo m
  let b ← branch xs (lo+m) (len-m)
  return Lean.mkApp4 (Lean.mkConst ``Index.branch) Build.itemType (Lean.mkRawNatLit (lo+m)) a b

run_cmd Lean.Elab.Command.liftCoreM do
  let xs ← rows
  Index.Build.define `TrackSharpFront.face (Index.Build.natTo Build.itemType)
    (← branch xs 0 xs.size)

theorem face_eq (i : Nat) (hi : i < 3400) : face i = item (beam frontData i) := by
  have he : (List.range frontData.size).map face =
      (List.range frontData.size).map (fun i => item (beam frontData i)) := by
    rw [list_items,front_items,front_size]
    rfl
  exact List.map_inj_left.mp he i (List.mem_range.mpr (by rw [front_size]; exact hi))

/-- The two slopes for shortfall e/10^8 use one exact denominator. -/
def base : Nat := 60*10^18
def low (e : Nat) : Nat := 52*(43*e*10^10+60*6576879^2)
def high (e : Nat) : Nat := 39*e*30*10^10
def den : Nat := 2*base^2*28^4

def u (k : Int) : Nat := (1+2*k).natAbs^2
def sq (n : Nat) (k : Int) : Nat :=
  (196*(n+1)^2+u k)*(196*((n:Int)-1).natAbs^2+u k)
def basic (n : Nat) (k : Int) : Nat :=
  if n = 1 then min (27*den) (85*u k*(2*base^2*28^2)) else 27*den
/-- In the small-information case the input e is the upper endpoint
in units of 10^-8. The numerator here has denominator 28*10^8. -/
def short (e n : Nat) (k : Int) : Nat :=
  let t := (1+2*k).natAbs
  13 * (if n = 0 then e*(28+t)+12735*10*28 else e*(14*(n-1)+t))
def coeff (pol : Bool) (e n : Nat) (k : Int) : Nat :=
  min (basic n k) (if pol then (short e n k * (60*10^10*28))^2
    else (if n = 0 then low e else high e)^2*sq n k)
def up (x : Nat) : Nat := (10^12*x+(den-1))/den
def price (pol : Bool) (e : Nat) (x : Item) : Int :=
  Int.ofNat (x.wt.natAbs^2 * up (coeff pol e x.key.1 x.key.2))

noncomputable def f0 (pol : Bool) (e i : Nat) : Int :=
  if (face i).key.1 = 0 then price pol e (face i) else 0
noncomputable def f1 (pol : Bool) (e i : Nat) : Int :=
  if (face i).key.1 = 0 then 0 else price pol e (face i)

#print axioms face_eq
end TrackSharpFront
