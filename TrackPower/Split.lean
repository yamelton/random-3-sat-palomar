module
public import TrackPower.Pass
import all TrackPower.Pass
@[expose] public section


/-! Specialize the sums with their two inputs abstract. This separates
the power ladder from the computation of its argument during conversion. -/
namespace TrackPower
open ThreeSat Packet

abbrev Total := ℕ → ℕ → B × B

def aggregate (a neg : Bool) (l : List Mark) (m e : ℕ) :=
  sums a neg ⟨m,e⟩ l B.zero B.zero

def join (a neg : Bool) (f : Total) (p n e : ℕ) :=
  let w := B.mk ⟨p,n⟩ e
  let t := ex w
  let x := Q.take (arg w) neg
  let s := f x.m x.e
  let v := if a then
    (s.1.add (w.mul t),s.2.sub ((t.sub ((w.neg.scale 2).div 3).evalExp).scale 3))
  else
    ((((t.mul t).mul t).mul s.1).sub (t.mul t),
      ((t.mul t).mul s.2).sub ((w.neg.scale 3).div 2).evalExp)
  Q.agrees (arg w) neg &&
    Nat.ble (v.1.size*10^13) ((if a then 4 else 2)*d) &&
    Nat.ble (v.2.size*10^12) (2*d)

theorem joined (a neg : Bool) (l : List Mark) (f : Total) (g : Rule)
    (hf : f = aggregate a neg l) (hg : g = join a neg f) :
    g = rule a neg l := by
  subst g f
  rfl

end TrackPower

