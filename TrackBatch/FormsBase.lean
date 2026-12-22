module
public import TrackPower.Window
import all TrackPower.Window
public import TrackBatch.Index
import all TrackBatch.Index
@[expose] public section


/-! Common storage convention for the 10 by 10 reduced forms. Each
frequency uses one integer containing one hundred 64-bit lanes. -/
namespace TrackBatch.Forms
open ThreeSat Packet Radar TrackPower

def formAt (x : Nat → Nat) (k i j : Nat) :=
  Dense.digit 64 (x k) (Nat.add (Nat.mul 10 i) j)

def form (b : Cascade.Band) (input : Limit.Inputs) :=
  let g := TrackPower.Window.grid b input
  let f := TrackPower.Window.shifts g b
  let q := (TrackPower.Window.view b f).prices
  Cascade.smallForms rearData right.size b (Cascade.radii left right g b) q

namespace Generation
open Lean Index.Build

def payload (name : Name) (k : Nat) := Name.num (name ++ `words) k

def read (name : Name) (r : Nat) : CoreM (Array Nat) := do
  (Array.range r).mapM fun k => do readRaw (← readDefinition (payload name k))

end Generation
end TrackBatch.Forms
