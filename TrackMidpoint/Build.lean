module
public import TrackMidpoint.Rows
import all TrackMidpoint.Rows
public import Lean
@[expose] public section


/-! A generator of kernel proofs. All words proposed by this generator
are checked by conversion against the original string literals. -/
namespace TrackMidpoint

theorem certify (n : Nat) (cs : List Char) (rows : List Row)
    (h₁ : ascii cs = true) (h₂ : wordsAux cs 7 0 = rows.flatMap Row.contents)
    (h₃ : rows.all (Row.valid n) = true) : Encoded n (String.ofList cs) rows := by
  unfold Encoded words
  change ascii (String.ofList cs).toList = true ∧ _
  rw [String.toList_ofList]
  exact ⟨h₁,h₂,h₃⟩

namespace Build
open Lean
set_option Elab.async false
set_option maxHeartbeats 0
set_option maxRecDepth 8192

def type0 := Level.succ .zero
def ltype (a : Expr) := mkApp (mkConst `List [.zero]) a
def lnil (a : Expr) := mkApp (mkConst `List.nil [.zero]) a
def lcons (a b c : Expr) := mkApp3 (mkConst `List.cons [.zero]) a b c
def refl (ty x : Expr) := mkApp2 (mkConst `Eq.refl [type0]) ty x
def reflTrue := refl (mkConst `Bool) (mkConst `Bool.true)
def eq (ty x y : Expr) := mkApp3 (mkConst `Eq [type0]) ty x y

def rowTy := mkConst `TrackMidpoint.Row
def rowsTy := ltype rowTy
def oneBlock (rear : Bool) (i : Nat) :=
  Name.num (if rear then `TrackMidpoint.rearBlock else `TrackMidpoint.frontBlock) i
def certificate (rear : Bool) (i : Nat) :=
  Name.num (if rear then `TrackMidpoint.rearEncoding else `TrackMidpoint.frontEncoding) i
def chartName (rear : Bool) :=
  if rear then `ThreeSat.Radar.rearData else `ThreeSat.Radar.frontData
def count (rear : Bool) := if rear then 91 else 166

partial def extract (e : Expr) (out : Array String) : CoreM (Array String) := do
  let e := e.consumeMData
  if let .letE _ _ v b _ := e then return ← extract (b.instantiate1 v) out
  if e.isAppOfArity `List.nil 1 then return out
  if e.isAppOfArity `List.cons 3 then
    let .lit (.strVal s) := (e.getAppArgs[1]!).consumeMData
      | throwError "expected literal string"
    return ← extract e.appArg! (out.push s)
  throwError "unexpected chart data"

def strings (rear : Bool) : CoreM (Array String) := do
  let some (.defnInfo d) := (← getEnv).find? (chartName rear) | throwError "missing chart"
  unless d.value.isAppOfArity `ThreeSat.Radar.assemble 3 do throwError "expected assemble"
  let e := d.value.appArg!
  unless e.isAppOfArity `List.toArray 2 do throwError "expected literal array"
  extract e.appArg! #[]

def rawRow (n : Nat) (b : ByteArray) (i : Nat) : Expr := Id.run do
  let word (j : Nat) := Id.run do
    let mut v := 0
    for k in [0:8] do
      v := v*64 + b[8*(stride n*i+j)+k]!.toNat - 48
    return mkRawNatLit v
  let mut re := lnil (mkConst `Nat)
  let mut im := re
  for k in [0:n] do
    re := lcons (mkConst `Nat) (word (n+1-k)) re
    im := lcons (mkConst `Nat) (word (n+n+1-k)) im
  return mkApp4 (mkConst `TrackMidpoint.Row.mk) (word 0) (word 1) re im

def rawRows (n : Nat) (s : String) : Expr := Id.run do
  let mut out := lnil rowTy
  let b := s.toUTF8
  let m := b.size / (8*stride n)
  for i in [0:m] do out := lcons rowTy (rawRow n b (m-1-i)) out
  return out

def declare (name : Name) (ty body : Expr) : CoreM Unit :=
  addDecl (.defnDecl {
    name, levelParams:=[], type:=ty, value:=body,
    hints:=.regular 1, safety:=.safe})

def prove (name : Name) (ty body : Expr) : CoreM Unit :=
  addDecl (.thmDecl {name,levelParams:=[],type:=ty,value:=body})

def block (rear : Bool) (i : Nat) (s : String) : CoreM Unit := do
  let t ← IO.monoMsNow
  let hb ← IO.getNumHeartbeats
  let n := mkRawNatLit (count rear)
  let r := mkConst (oneBlock rear i)
  declare (oneBlock rear i) rowsTy (rawRows (count rear) s)
  let text := mkStrLit s
  let mut cs := lnil (mkConst `Char)
  for c in s.toList.reverse do
    cs := lcons (mkConst `Char) (mkApp (mkConst `Char.ofNat) (mkRawNatLit c.toNat)) cs
  let lhs := mkApp3 (mkConst `TrackMidpoint.wordsAux) cs (mkRawNatLit 7) (mkRawNatLit 0)
  let h := mkApp6 (mkConst `TrackMidpoint.certify) n cs r reflTrue
    (refl (ltype (mkConst `Nat)) lhs) reflTrue
  prove (certificate rear i) (mkApp3 (mkConst `TrackMidpoint.Encoded) n text r) h
  IO.println s!"{oneBlock rear i} checked in {(← IO.monoMsNow)-t}ms, {(← IO.getNumHeartbeats)-hb} heartbeats"
  (← IO.getStdout).flush

def part (rear : Bool) (first stop : Nat) : CoreM Unit := do
  let ss ← strings rear
  for i in [first:stop] do
    let some s := ss[i]? | throwError "block index out of range"
    block rear i s

end Build
end TrackMidpoint
