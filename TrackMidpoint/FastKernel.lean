module
public import TrackMidpoint.Charge
import all TrackMidpoint.Charge
@[expose] public section


/-! Specialize the arithmetic once per row. A block is a fold over
abstract addition and row functions. Conversion checks its ordered
indices and integer literals independently of the five sample inputs. -/
namespace TrackMidpoint.Fast
open ThreeSat TrackBatch Charge
set_option maxHeartbeats 800000
set_option maxRecDepth 8192
set_option exponentiation.threshold 1024

abbrev Axis := Nat → Nat
abbrev Cost := Radix.Data → Axis → Axis → Axis → Nat → Nat
abbrev Emit := Nat → Nat → Nat → Nat → Nat → Nat → Nat → Nat
abbrev Code := (Nat → Nat → Nat) → Emit → Emit → Nat

def product (shift x y : Nat) :=
  Nat.land (Nat.shiftRight (Nat.mul x y) shift) (Nat.sub (Nat.pow 2 128) 1)

def term (shift y bias top gain z x offset : Nat) :=
  let p := Nat.add (Nat.shiftLeft (product shift x y) 466) top
  let q := Nat.add (Nat.add bias offset) (Nat.mul gain z)
  costOf p q

def emit (n : Nat) (y : Radix.Data) (h u v : Axis) (b : Nat) : Emit :=
  fun j k w r i cr ci =>
    let shift := Nat.mul 128 (Nat.sub n 1)
    let bias := Nat.shiftLeft y.total 513
    let gain := Nat.mul (h j) w
    let top := Nat.add (Nat.shiftLeft n 575) (Nat.shiftLeft gain 261)
    let topR := Nat.add top (Nat.shiftLeft (Nat.mul b w) 260)
    Nat.add (term shift y.word bias topR gain (u k) r cr)
      (term shift y.word bias top gain (v k) i ci)

def write (p : PackedBeam) (pos neg : Emit) :=
  let e := if 0 ≤ p.key.2 then pos else neg
  e p.key.1 (index p.key.2) p.wt.toNat p.re.word p.im.word
    (Nat.shiftLeft p.re.total 528) (Nat.shiftLeft p.im.total 528)

noncomputable def lower (both : Bool) (xs : List PackedBeam) (add : Nat → Nat → Nat)
    (pos neg : Emit) : Bool → Nat :=
  List.rec (motive := fun _ => Bool → Nat) (fun _ => 0)
    (fun p _ ih take => bif take then add (write p pos neg) (ih (!both)) else ih true)
    xs

noncomputable def code (both : Bool) (xs : List PackedBeam) : Code :=
  fun add pos neg => lower both xs add pos neg true

def execute (both : Bool) (n : Nat) (c : Code) : Cost :=
  fun y h u v b =>
    let s := c Nat.add (emit n y h u v b) (emit n y h u (fun k => Nat.sub (2^262) (v k)) b)
    bif both then Nat.add s s else s

def join (f g : Cost) : Cost := fun y h u v b => Nat.add (f y h u v b) (g y h u v b)
def zero : Cost := fun _ _ _ _ _ => 0
noncomputable def original (both : Bool) (n : Nat) (xs : List PackedBeam) : Cost :=
  fun y h u v b => bound both (estimate n y h u v b) xs

end TrackMidpoint.Fast
