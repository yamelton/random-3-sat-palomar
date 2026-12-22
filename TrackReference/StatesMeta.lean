module
public import TrackReference.State
import all TrackReference.State
public import TrackReference.Transfer
import all TrackReference.Transfer
@[expose] public section


/-! Proposals for the 62 steps. The only evidence added is kernel
conversion plus the coefficient-uniqueness theorem in Packed.advance.
In particular no proposed state is accepted merely because its packed
value was computed here. -/

namespace TrackReference.StatesMeta
open ThreeSat ThreeSat.Reference Packed Lean
set_option maxHeartbeats 0
set_option maxRecDepth 8192

def vectorType := Packet.lst Packet.ints
def literal (xs : V) := Packet.asList Packet.ints (xs.toArray.map Packet.sint)
def put (key : Name) (xs : V) := Packet.define key vectorType (literal xs)

def truth (key : Name) (test : Expr) : CoreM Expr := do
  let t := mkConst `Bool.true
  Packet.certify key (Packet.eq (mkConst `Bool) test t) (Packet.refl (mkConst `Bool) t)

def equal (key : Name) (lhs rhs : Expr) : CoreM Expr :=
  Packet.certify key (Packet.eq vectorType lhs rhs) (Packet.refl vectorType lhs)

def printed : CoreM M := do
  let s ← Packet.source `TrackReference.Input.raw
  return (s.splitOn "\n").map fun line =>
    (line.splitOn " ").map fun x => x.toInt?.getD 0

def base : Int := 2^368
def stride : Int := base^38
def scale0 : Int := 2^150
def rate0 : Int := 6400176441036665715915

def poly (v : V) := v.foldr (fun x s => x + base*s) (0:Int)

def debts (R : M) : V := Id.run do
  let mut d := #[]
  for k in [0:54] do
    for v in R do
      let g := (v.drop (2052-k*38)).foldl (fun s y => s+(y.natAbs:Int)) (0:Int)
      d := d.push (10^16 + g)
  return d.toList

def product (rows v : V) : V := Id.run do
  let mut cols := Array.replicate 38 (0:Int)
  let a := v.toArray
  for i in [0:2052] do
    let j := 2051-i
    cols := cols.modify (j%38) (fun u => a[j]! + stride*u)
  let mut z := 0
  for x in rows, y in cols do
    z := z+x*y
  let mut t := (z%(stride^54)).toNat
  let mut out := #[]
  for _ in [0:2052] do
    let r := t &&& ((1 <<< 368)-1)
    if r ≥ (1 <<< 367) then
      out := out.push ((r:Int)-base)
      t := (t >>> 368)+1
    else
      out := out.push (r:Int)
      t := t >>> 368
  return out.toList

def seed : Data := ⟨scale0::List.replicate 2051 0,List.replicate 2052 0,0,0⟩

def computeNext (k : Nat) (d p : V) (s : Data) : Data := Id.run do
  let mut u := 0
  for x in s.current, y in d do
    u := u+(x.natAbs:Int)*y
  let e := 7 * (s.error + (u/scale0 + 1)) / ((k:Int)+1) + 1 + 2052
  let next := p.map fun x => x*rate0/(scale0*10^21*((k:Int)+1))
  return ⟨next,List.zipWith (·+·) s.acc s.current,e,s.budget+s.error⟩

def putData (key : Name) (s : Data) : CoreM Expr := do
  let v ← put (key ++ `current) s.current
  let a ← put (key ++ `acc) s.acc
  let body := mkApp4 (mkConst `TrackReference.Packed.Data.mk)
    v a (Packet.sint s.error) (Packet.sint s.budget)
  Packet.define key (mkConst `TrackReference.Packed.Data) body

def setup (name : Name) (doPacks := true) (doDebts := true) : CoreM Unit := do
  let R := mkConst `TrackReference.Input.table
  let t ← IO.monoMsNow
  let h ← IO.getNumHeartbeats
  let src ← printed
  let shape ← truth (name ++ `shape) (mkApp (mkConst `TrackReference.Packed.shape) R)
  Packet.note (name ++ `shape) t h
  unless doPacks do return
  let rows ← put (name ++ `encoded) (src.map poly)
  let hr ← equal (name ++ `packs) rows (mkApp (mkConst `TrackReference.Packed.rowPacks) R)
  Packet.note (name ++ `packs) t h
  unless doDebts do return
  let d ← put (name ++ `debt) (debts src)
  let hd ← equal (name ++ `debtOk) d (mkApp (mkConst `TrackReference.Packed.debtData) R)
  let _ ← Packet.certify (name ++ `ready)
    (mkApp3 (mkConst `TrackReference.Packed.Ready) R rows d)
    (mkApp6 (mkConst `TrackReference.Packed.Ready.mk) R rows d shape hr hd)
  Packet.note (name ++ `ready) t h

def certifySteps (basis name : Name) (steps := 62) : CoreM Unit := do
  let R := mkConst `TrackReference.Input.table
  let rows := mkConst (basis ++ `encoded)
  let d := mkConst (basis ++ `debt)
  let ready := mkConst (basis ++ `ready)
  let t ← IO.monoMsNow
  let h ← IO.getNumHeartbeats
  let src ← printed
  let r := src.map poly
  let debt := debts src
  let mut data := seed
  let mut s := mkConst `TrackReference.Packed.initial
  let mut witness := mkApp (mkConst `TrackReference.Packed.initial_ok) R
  for k in [0:steps] do
    let key := Name.num name (k+1)
    let out := product r data.current
    let ds := computeNext k debt out data
    let p ← put (key ++ `product) out
    let dest ← putData key ds
    let v := mkApp (mkConst `TrackReference.Packed.Data.current) s
    let good := mkConst `TrackReference.Packed.good
    let hv ← truth (key ++ `currentBound) (mkApp2 good (mkConst `TrackReference.Packed.C) v)
    let hp ← truth (key ++ `productBound) (mkApp2 good (mkConst `TrackReference.Packed.P) p)
    let ht ← truth (key ++ `multiply) (mkApp3 (mkConst `TrackReference.Packed.productTest) rows v p)
    let cv := mkApp (mkConst `TrackReference.Packed.Data.current) dest
    let ac := mkApp (mkConst `TrackReference.Packed.Data.acc) dest
    let er := mkApp (mkConst `TrackReference.Packed.Data.error) dest
    let bg := mkApp (mkConst `TrackReference.Packed.Data.budget) dest
    let proof := mkAppN (mkConst `TrackReference.Packed.advance)
      #[R,rows,d,mkRawNatLit k,s,dest,p,ready,witness,hv,hp,ht,Packet.refl vectorType cv,
        Packet.refl vectorType ac,Packet.refl Packet.ints er,Packet.refl Packet.ints bg]
    let ty := mkApp3 (mkConst `TrackReference.Packed.Represents) R (mkRawNatLit (k+1)) dest
    witness ← Packet.certify (key ++ `ok) ty proof
    s := dest
    data := ds
    Packet.note key t h
  if steps == 62 then
    let finalState ← Packet.define (name ++ `result) (mkConst `TrackReference.Packed.Data) s
    let _ ← Packet.certify (name ++ `done)
      (mkApp3 (mkConst `TrackReference.Packed.Represents) R (mkRawNatLit 62) finalState) witness

end TrackReference.StatesMeta
