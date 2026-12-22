module
public import SatRadar
import all SatRadar
public import SatPhase
import all SatPhase
@[expose] public section


/-! Compact trial table. Each entry is verified against the product
list. The table only records the real part before the rate multiplier. -/
namespace ThreeSat.Tint
open Enclosure Radar

def J : Nat := 81
def K : Nat := 729
def cent : Int := 10^12

abbrev Chart := Array Linear.Big

def unwind (str : String) : Linear.Big :=
  let v := str.toUTF8
  Linear.tab (v.size/8) fun k => (takeBits v (8*k) 8 0:Int) - cent

def entry (a : Chart) (j k : Nat) := (Box.rat (Linear.val (get a j) k) cent).grow (3*D/cent)
def paid (a : Chart) (L : Phase.Panel) :=
  let t := Phase.panel D0 L J K
  Packet.rangeAll J fun j =>
    Packet.rangeAll K fun k =>
      let x := entry a j k
      let y := Phase.cell t j k
      decide (x.lo ≤ y.lo ∧ y.hi ≤ x.hi)

def levels (a : Chart) : Phase.Table :=
  let b := arr K fun k => Phase.toll D0 k
  arr J fun j =>
    arr K fun k =>
      let u := ((get b k).scale (3*2^((j+1)/2))).hi
      Phase.rateBox * ((entry a j k).grow u - 1)

end ThreeSat.Tint

