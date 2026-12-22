module
public import TrackSlope.Acc
import all TrackSlope.Acc
public import TrackSlope.Program
import all TrackSlope.Program
@[expose] public section


/-! Raw expression builders matching the checked segment operations. -/
namespace TrackSlope.Raw
open Lean

structure Acc where
  q : N
  aw : N
  atot : N
  bad : N
  vp : N
  vn : N
  a2 : N
  b2 : N
  e2 : N

namespace Acc

def put (x : Acc) := mkAppN (mkConst ``TrackSlope.Acc.mk)
  #[x.q.e,x.aw.e,x.atot.e,x.bad.e,x.vp.e,x.vn.e,x.a2.e,x.b2.e,x.e2.e]

def take (x : Expr) : Acc :=
  let proj := fun name => N.mk (mkApp (mkConst name) x)
  ⟨proj ``TrackSlope.Acc.q,proj ``TrackSlope.Acc.aw,proj ``TrackSlope.Acc.atot,
    proj ``TrackSlope.Acc.bad,proj ``TrackSlope.Acc.vp,proj ``TrackSlope.Acc.vn,
    proj ``TrackSlope.Acc.a2,proj ``TrackSlope.Acc.b2,proj ``TrackSlope.Acc.e2⟩

def empty : Acc := ⟨0,0,0,0,0,0,0,0,0⟩

def singleton (x : Output) : Acc :=
  let p := x.a.p+lit (2^50)
  let a := p-x.a.n
  let bad := x.a.n-p+(a-lit (2^51))+(x.q-65536)
  ⟨x.q,a,a,bad,x.v.p,x.v.n,x.a2,x.b2,x.e2⟩

def shifted (qShift aShift : N) (x y : Acc) : Acc :=
  ⟨x.q+y.q.shl qShift,x.aw.shl aShift+y.aw,x.atot+y.atot,x.bad+y.bad,
    x.vp+y.vp,x.vn+y.vn,x.a2+y.a2,x.b2+y.b2,x.e2+y.e2⟩

def join (n m : Nat) (x y : Acc) : Acc := shifted (lit (32*n)) (lit (128*m)) x y

def joinN (n m : N) (x y : Acc) : Acc := shifted (32*n) (128*m) x y

end Acc

def Output.take (x : Expr) : Output :=
  let proj := fun name => N.mk (mkApp (mkConst name) x)
  ⟨proj ``TrackSlope.Cell.q,⟨proj ``TrackSlope.Cell.ap,proj ``TrackSlope.Cell.an⟩,
    ⟨proj ``TrackSlope.Cell.vp,proj ``TrackSlope.Cell.vn⟩,proj ``TrackSlope.Cell.a2,
    proj ``TrackSlope.Cell.b2,proj ``TrackSlope.Cell.e2⟩

end TrackSlope.Raw
