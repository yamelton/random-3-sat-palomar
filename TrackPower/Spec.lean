module
public import TrackBatch.CertificateWord
public import TrackPower.Block
import all TrackPower.Block
public import TrackMidpoint.Program
import all TrackMidpoint.Program
public import TrackSlope.AccProgram
import all TrackSlope.AccProgram
@[expose] public section


/-! Specialize a short interval of rear rows to a function of one
front mode. Each function is checked by conversion once, and can be
used at any of the 23 bands. -/
namespace TrackPower.Window.Gen
open Lean TrackMidpoint TrackMidpoint.Build TrackSlope.Raw
set_option maxHeartbeats 0
set_option maxRecDepth 8192
set_option Elab.async false

/-- Tags give wide literals distinct low limbs for the kernel hash table.
Matching real parts in consecutive mirrored rows use one tag. Conversion
to the original untagged value is checked for each program. -/
def tagged (id a : Nat) : N :=
  (lit ((a <<< 16) + id%65536)).shr 16

def field (u : Expr) (n : Name) : N := ⟨mkApp (mkConst n) u⟩

def argument (id : ℕ) (u : Expr) (b : PackedBeam) : Input :=
  let j := lit b.key.1
  let t := lit (frequency b)
  let w := lit b.wt.toNat
  let r := tagged (4*(id/2)) b.re.word
  let i := tagged (4*id+1) b.im.word
  let cr := tagged (4*(id/2)+2) (b.re.total <<< 50)
  let ci := tagged (4*id+3) (b.im.total <<< 50)
  let row := j + field u ``Mode.row
  let v := field u ``Mode.ref
  let col := t-v+(v-t)
  let tbl := N.mk (mkApp (mkConst ``TrackSlope.catalogRow) row.e)
  let x := (tbl.shr (208*col)).mask 208
  let y := ((field u ``Mode.top).shr (152*j)).mask 152
  let p := ((r*field u ``Mode.re).shr (lit 11520)).mask 128 + (field u ``Mode.ip+ci)
  let n := ((i*field u ``Mode.im).shr (lit 11520)).mask 128 + (field u ``Mode.rp+cr)
  let z := (S.mk p n).div (lit (2^47))
  Input.mk (x.mask 52) ((x.shr 52).mask 48) ((x.shr 100).mask 98) (x.shr 198)
    (y.mask 52) (y.shr 52) (field u ``Mode.mass * w) z.p z.n (mkApp (mkConst ``Mode.cut) u)

structure Agg where
  q : N
  atot : N
  bad : N
  vp : N
  vn : N
  a2 : N
  b2 : N
  e2 : N
  re : N
  im : N

namespace Agg

def put (x : Agg) := mkAppN (mkConst ``Bag.mk)
  #[x.q.e,x.atot.e,x.bad.e,x.vp.e,x.vn.e,x.a2.e,x.b2.e,x.e2.e,x.re.e,x.im.e]

def empty : Agg := ⟨0,0,0,0,0,0,0,0,0,0⟩

def single (id : ℕ) (b : PackedBeam) (x : Output) : Agg :=
  let t := Acc.singleton x
  ⟨t.q,t.atot,t.bad,t.vp,t.vn,t.a2,t.b2,t.e2,
   t.atot*tagged (4*(id/2)) b.re.word,t.atot*tagged (4*id+1) b.im.word⟩

def join (n : ℕ) (x y : Agg) : Agg :=
  ⟨x.q+y.q.shl (lit (32*n)),x.atot+y.atot,x.bad+y.bad,
   x.vp+y.vp,x.vn+y.vn,x.a2+y.a2,x.b2+y.b2,x.e2+y.e2,x.re+y.re,x.im+y.im⟩

end Agg

def body (start : ℕ) (qs : Array PackedBeam) : Expr := Id.run do
  let mut t := Agg.empty
  for k in [0:qs.size] do
    let j := qs.size-k-1
    let some b := qs[j]? | continue
    let c := quickCell (argument (start+j) (mkBVar 0) b)
    t := Agg.join 1 (Agg.single (start+j) b c) t
  return ShareCommon.shareCommon' (mkLambda `mode .default (mkConst ``Mode) t.put)

def script (nm : Name) (start : Nat) (xs : Expr) (qs : Array PackedBeam) : CoreM Unit := do
  let ty := mkConst ``Evaluator
  declare nm ty (body start qs)
  let f := mkConst nm
  let rhs := mkApp (mkConst ``accumulate) xs
  prove (nm ++ `eq) (eq ty f rhs) (refl ty f)

def natData (x y : Nat) :=
  mkApp2 (mkConst ``TrackBatch.Radix.Data.mk) (TrackBatch.CertificateWord.encode x) (mkRawNatLit y)

def modeExpr (m : Mode) := mkApp9 (mkConst ``Mode.mk)
  (mkRawNatLit m.row) (mkRawNatLit m.ref) (mkRawNatLit m.mass) (mkRawNatLit m.top)
  (mkConst (if m.cut then ``Bool.true else ``Bool.false))
  (mkRawNatLit m.re) (mkRawNatLit m.im) (mkRawNatLit m.rp) (mkRawNatLit m.ip)

def valueExpr (c : Bag) := mkAppN (mkConst ``Bag.mk)
  #[mkRawNatLit c.q,mkRawNatLit c.atot,mkRawNatLit c.bad,
    mkRawNatLit c.vp,mkRawNatLit c.vn,mkRawNatLit c.a2,mkRawNatLit c.b2,mkRawNatLit c.e2,
    mkRawNatLit c.re,mkRawNatLit c.im]

end TrackPower.Window.Gen
