module
public import TrackReference.WindowCert
import all TrackReference.WindowCert
@[expose] public section


/-!
The proposed rows are computed from the published arrays. The proofs
of their equations refer only to the independently checked input
words and the already established prior table bounds. Proposed
numbers that differ from those equations fail kernel conversion.
-/

namespace TrackReference.Windows.Build
open ThreeSat Enclosure TrackPower TrackPower.Window TrackPower.Moment
open TrackPower.Moment.Generate TrackBatch Lean
set_option maxHeartbeats 0
set_option maxRecDepth 8192
set_option Elab.async false

def nat := mkConst `Nat
def signed := mkConst `Int
def stampTy := mkConst `TrackReference.Windows.Stamp
def amountTy := mkConst `TrackReference.Windows.Amount
def dataTy := mkConst `TrackBatch.Radix.Data
def intLit (x : Int) :=
  match x with
  | .ofNat n => mkApp (mkConst `Int.ofNat) (mkRawNatLit n)
  | .negSucc n => mkApp (mkConst `Int.negSucc) (mkRawNatLit n)
def boolLit (b : Bool) := mkConst (if b then `Bool.true else `Bool.false)
def qLit (q : Q) :=
  mkApp2 (mkConst `TrackPower.Q.mk) (mkRawNatLit q.m) (mkRawNatLit q.e)
def amountLit (a : Amount) :=
  mkApp2 (mkConst `TrackReference.Windows.Amount.mk) (qLit a.v) (qLit a.z)
def chargeLit (a : Charge) :=
  mkApp2 (mkConst `TrackReference.Windows.Charge.mk) (mkRawNatLit a.degree) (amountLit a.part)
def stampLit (s : Stamp) :=
  mkApp5 (mkConst `TrackReference.Windows.Stamp.mk) (mkRawNatLit s.v) (mkRawNatLit s.d)
    (mkRawNatLit s.u) (mkRawNatLit s.fee) (boolLit s.ok)
def dataLit (c : Radix.Data) :=
  mkApp2 (mkConst `TrackBatch.Radix.Data.mk) (mkRawNatLit c.word) (mkRawNatLit c.total)

def range (n : Nat) := mkApp (mkConst `List.range) (mkRawNatLit n)
def reflTrue := refl (mkConst `Bool) (boolLit true)
def prove (key : Name) (ty body : Expr) : CoreM Unit :=
  addDecl (.thmDecl {name:=key,levelParams:=[],type:=ty,value:=body})

def extract (id : Name) : CoreM (List Nat) := do
  let .defnInfo d ← getConstInfo id | throwError "expected input row list {id}"
  let mut l := d.value
  let mut out := #[]
  for _ in [0:166] do
    unless l.isAppOfArity `List.cons 3 do throwError "short input {id}"
    let .lit (.natVal x) := l.appFn!.appArg! | throwError "non-literal input {id}"
    out := out.push x
    l := l.appArg!
  unless l.isAppOfArity `List.nil 1 do throwError "long input {id}"
  return out.toList

def rawNode (r : Packet.Mark) : Node :=
  ⟨r.degree,r.coeff.toNat,r.angle.toNat⟩
def rawN (i : Nat) := rawNode (Packet.read Packet.left i)
def rawM (j : Nat) := rawNode (Packet.read Packet.right j)

structure Source where
  pole : Sheet
  diagonal : Array Sheet

def sources : Source :=
  ⟨encode (line cols pole), (rows.map (fun v => encode (line cols v))).toArray⟩

def rawP (s : Source) (pol : Bool) (i j : Nat) :=
  unpack (if pol then s.pole else s.diagonal[i]!) j

def rawCharges (s : Source) :=
  (List.range 166).map (fun i => charge (rawN i) (rawM 0) (rawP s false i 0))

def rawLedger (cs : List Charge) (i : Nat) := sums cs (rawN i).degree

def setup (name : Name) : CoreM Unit := do
  let cm := name ++ `charges
  let nm := name ++ `amounts
  let ty := mkConst `TrackReference.Windows.Charge
  let L := rawCharges sources
  constant cm (listTy ty) (literal ty chargeLit L)
  verify (cm ++ `ok) (listTy ty) (mkConst `TrackReference.Windows.charges) (mkConst cm)
  literalMap nm nat amountTy (mkApp (mkConst `TrackReference.Windows.ledger) (mkConst cm))
    (range 166) amountLit (rawLedger L) (List.range 166) 8
  let h := mkApp4 (mkConst `TrackReference.Windows.ledgers_eq)
    (mkConst cm) (mkConst nm) (mkConst (cm ++ `ok)) (mkConst (nm ++ `ok))
  let target := equals (listTy amountTy) (mkConst `TrackReference.Windows.ledgers) (mkConst nm)
  prove (name ++ `ready) target h

def rawRegistry (s : Source) (xs T : List ℕ) (V : List ℤ) (pol : Bool) (i : ℕ) :=
  rowCode (fun j => sample T (rawN i) (rawM j) (rawP s pol i j)
    (rawP s true i j) (kth V i).toNat (xMat xs i j)) 91 0

def log (nm : Name) (t h : Nat) : CoreM Unit := do
  IO.println s!"{nm} after {(← IO.monoMsNow)-t} ms, {(← IO.getNumHeartbeats)-h} heartbeats"
  (← IO.getStdout).flush

def tables (basis name wordName : Name) (band : Cascade.Band) (step : Nat)
    (pilot := false) : CoreM Unit := do
  let t ← IO.monoMsNow
  let h ← IO.getNumHeartbeats
  let s := sources
  let xs ← extract wordName
  let A := mkConst (basis ++ `amounts)
  let amountValues := (List.range 166).map (rawLedger (rawCharges s))
  let r := (Limit.loss band.h0).toNat
  let f := mkRawNatLit r
  let S := tiers r
  let nameS := name ++ `sides
  constant nameS (listTy nat) (literal nat mkRawNatLit S)
  verify (nameS ++ `ok) (listTy nat) (mkApp (mkConst `TrackReference.Windows.tiers) f) (mkConst nameS)
  log nameS t h
  let nm := name ++ `base
  let V := amountValues.map (scalar r)
  literalMap nm amountTy signed (mkApp (mkConst `TrackReference.Windows.scalar) f)
    A intLit (scalar r) amountValues 16
  let state := mkApp5 (mkConst `TrackReference.Windows.charges_eq) f A (mkConst nm)
    (mkConst (basis ++ `ready)) (mkConst (nm ++ `ok))
  let typ := equals (listTy signed) (mkConst nm) (mkApp (mkConst `TrackReference.Windows.faces) f)
  prove (name ++ `faces) typ state
  log nm t h
  let lm := name ++ `rows
  let out := mkApp4 (mkConst `TrackReference.Windows.registry)
    (mkConst wordName) (mkConst nameS) (mkConst nm) (boolLit band.pol)
  let raw := rawRegistry s xs S V band.pol
  literalMap lm nat stampTy out (range 166) stampLit raw (List.range 166) step pilot
  log lm t h
  if pilot then return
  let cm := name ++ `columns
  let records := (List.range 166).map raw
  let col := mkApp (mkConst `TrackReference.Windows.packBack) (mkConst lm)
  literalMap cm nat dataTy col (range 91) dataLit (packBack records) (List.range 91) 8
  log cm t h

end TrackReference.Windows.Build
