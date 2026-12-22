module
public import TrackQuadrature.Circuit
import all TrackQuadrature.Circuit
@[expose] public section


namespace TrackQuadrature.Kernel
open Lean
set_option maxHeartbeats 0
set_option maxRecDepth 8192
set_option Elab.async false

def WB.odds (x : WB) : WB := Id.run do
  let mut sl : W := 0
  let mut sh : W := 0
  let mut pl := x.l
  let mut ph := x.h
  let ul := x.l*x.l/u
  let uh := ceilW (x.h*x.h) U
  for i in [:200] do
    sl := sl + pl/w (2*i+1)
    sh := sh + ceilW ph (2*i+1)
    pl := pl*ul/u
    ph := ceilW (ph*uh) U
  return ⟨sl,sh⟩

def WD.turn (a : WD) : WD := ⟨a.n,a.p⟩
def WA.turn (a : WA) : WA := ⟨a.h.turn,a.l.turn⟩
def WA.over (x : WA) (d : ℕ) : WA := ⟨x.l.lower d,x.h.upper d⟩
def WA.widenOne (x : WA) : WA := ⟨x.l.minus ⟨1,0⟩,x.h.plus ⟨1,0⟩⟩
def WB.trig (x : WB) : WC := Id.run do
  let a : WA := ⟨⟨x.l,0⟩,⟨x.h,0⟩⟩
  let z := (a.times a).turn
  let mut c : WA := ⟨⟨u,0⟩,⟨u,0⟩⟩
  let mut s := a
  let mut cv := c
  let mut sv := s
  for i in [1:51] do
    cv := (cv.times z).over ((2*i-1)*(2*i))
    sv := (sv.times z).over ((2*i)*(2*i+1))
    c := c.plus cv
    s := s.plus sv
  return ⟨c.widenOne,s.widenOne⟩

def compileExtra : CoreM Unit := do
  let x := WB.from (mkBVar 0)
  compileF `TrackQuadrature.Fast.odds ``B.odds [``B] ``B x.odds.toExpr
  compileF `TrackQuadrature.Fast.trig ``trig [``B] ``C x.trig.toExpr

end TrackQuadrature.Kernel
