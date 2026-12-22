module
public import TrackSlope.Raw
import all TrackSlope.Raw
public import TrackSlope.Cell
import all TrackSlope.Cell
@[expose] public section


/-! Straight-line form of the cell arithmetic. Applications may use
this once for each beam pair, independent of the band. -/
namespace TrackSlope.Raw
open Lean

structure Input where
  u : N
  e : N
  hi : N
  err : N
  g : N
  eg : N
  v : N
  zp : N
  zn : N
  cut : Expr

structure Output where
  q : N
  a : S
  v : S
  a2 : N
  b2 : N
  e2 : N

def Output.put (s : Output) := mkApp8 (mkConst ``TrackSlope.Cell.mk)
  s.q.e s.a.p.e s.a.n.e s.v.p.e s.v.n.e s.a2.e s.b2.e s.e2.e

def cell (E G : Name) (x : Input) : Output :=
  let off := lit offset
  let lim := x.u + lit anchor
  let v := x.v
  let zp := x.zp*lit (2^53)
  let zn := x.zn*lit (2^53)
  let step := (zp+v/2+off*v-zn)/v
  let i := ((lim-x.g)/lit (2^32)).low (N.choose x.cut ((lit 360448).low step) step)
  let pos := (lim-(x.g+i*lit (2^32)))/lit (2^36)
  let up := mkApp (mkConst E) i.e
  let h := N.mk (mkApp (mkConst ``TrackSlope.Up.hi) up)
  let err := N.mk (mkApp (mkConst ``TrackSlope.Up.err) up)
  let g := N.mk (mkApp (mkConst G) pos.e)
  let q := (lit 65536).low (x.eg*g/lit (2^176)+1)
  let c := S.mk h (lit (2^96))
  let e := S.mk (zp+v*off) (zn+v*i)
  let a := c.scale (v*x.hi)
  let w := e.scale (q*lit (2^161))
  let b := v*((x.hi*err+x.err*c.mag)*lit (2^46)+x.hi*c.mag*x.e)+lit (2^277)
  let r := (a.add (w.scale 2)).div (lit (2^231))
  let d := S.mk (h+off*lit (2^82)) (lit (2^96)+i*lit (2^82))
  let t := (d.scale (v*x.hi*v*16384)).add ((a.add w).mul e)
  ⟨q,r,t,r.mag.sq,b.sq,e.mag.sq⟩

def program (nm E G : Name) : CoreM Unit := do
  let x := mkBVar 5
  let y := mkBVar 4
  let inp : Input :=
    ⟨⟨mkApp (mkConst ``TrackSlope.Fixed.u) x⟩,⟨mkApp (mkConst ``TrackSlope.Fixed.e) x⟩,
     ⟨mkApp (mkConst ``TrackSlope.Fixed.hi) x⟩,⟨mkApp (mkConst ``TrackSlope.Fixed.err) x⟩,
     ⟨mkApp (mkConst ``TrackSlope.Roof.g) y⟩,⟨mkApp (mkConst ``TrackSlope.Roof.hi) y⟩,
     input 3,input 2,input 1,mkBVar 0⟩
  let args := [(`x,mkConst ``TrackSlope.Fixed),(`y,mkConst ``TrackSlope.Roof),(`v,nt),
    (`zp,nt),(`zn,nt),(`cut,mkConst ``Bool)]
  specialize nm args (mkConst ``TrackSlope.Cell) (cell E G inp).put
    (mkApp2 (mkConst ``TrackSlope.evaluate) (mkConst E) (mkConst G))

end TrackSlope.Raw
