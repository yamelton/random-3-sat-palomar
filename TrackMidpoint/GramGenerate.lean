module
public import TrackMidpoint.GramThin
import all TrackMidpoint.GramThin
public import TrackMidpoint.WideBuild
import all TrackMidpoint.WideBuild
public import TrackBatch.GramGenerator
import all TrackBatch.GramGenerator
@[expose] public section


/-! Compact Gram replay for the retained 830×830 matrix. The generated
proposal and all constants used in replay are untrusted. In particular,
each specialization is proved equal to its mathematical definition. -/
namespace TrackMidpoint.GramPrefix.Generation
open Lean TrackBatch TrackBatch.Index.Build
open Gram (Line bias)
open Gram.Generation (balance signed eqTrue)
set_option Elab.async false
set_option maxHeartbeats 0

/- A column of the triangular factor needs only the prefix through its
diagonal. The zero tail is the fixed bias in each 96-bit slot. Keep the
backward prefix once and reuse it in the checks of all later rows. -/
def padding (len : Nat) := Nat.mul (CertificateWord.ones 96 len) bias

def forwardWord (n k word : Nat) :=
  Nat.add word (Nat.shiftLeft (padding (n-k)) (96*k))

def backwardWord (n k rev : Nat) :=
  Nat.add (Nat.shiftLeft rev (96*(n-k))) (padding (n-k))

def maskWord (k : Nat) := Nat.sub (Nat.shiftLeft 1 (96*k)) 1

def prefixWord (k x : Nat) := CertificateWord.lanes 96 k 0 x [3]

def revName (name : Name) (i : Nat) := (Name.num name i) ++ `backward

def plan (name : Name) (xs : Array Line) : CoreM Expr := do
  let ty := mkConst ``Line
  let mut ls := #[]
  for i in [:xs.size] do
    let l := Name.num name i
    let z := xs[i]!
    let n := xs.size
    let k := i+1
    let lo := z.word &&& maskWord k
    let hi := z.rev >>> (96*(n-k))
    unless forwardWord n k lo == z.word && backwardWord n k hi == z.rev do
      throwError "nonzero Gram tail in row {i}"
    let v := revName name i
    define v (mkConst ``Nat) (prefixWord k hi)
    let w := mkApp3 (mkConst ``forwardWord) (nat n) (nat k) (prefixWord k lo)
    let r := mkApp3 (mkConst ``backwardWord) (nat n) (nat k) (mkConst v)
    define l ty (mkApp3 (mkConst ``Line.mk) w r (nat z.total))
    ls := ls.push (mkConst l)
  define name (natTo ty) (← balance ty ls 0 ls.size)
  return mkConst name

def specialize (id : Name) (stage rev : Expr) (e n j : Nat) (z : Line) (w : Expr) :
    CoreM Index.Build.Value := do
  let k := j+1
  let v := right n k ⟨z.rev,z.total⟩
  let mask := mkApp (mkConst ``maskWord) (nat k)
  let d := (z.word >>> (96*j)) &&& 2147483647
  let term := mkApp9 (mkConst ``scalar) (nat (64*j)) (nat (96*j))
    mask rev
    (nat (k*(bias*bias))) (nat (bias*v.total)) w (nat d) (nat e)
  let ty := mkConst ``Step
  define id ty term
  prove (id ++ `ok) (Build.eq ty (mkConst id) (mkApp stage (nat j))) (Build.refl ty (mkConst id))
  return Index.Build.reference id

def history (name rows : Name) (n : Nat) (e : Int) (xs : Array Line) (p : Expr) :
    CoreM (Array Index.Build.Value) := do
  let some planName := p.constName? | throwError "expected a Gram plan"
  let W := mkConst rows
  let E := Gram.Generation.signed e
  let N := nat n
  let stage := mkApp4 (mkConst ``step) W N E p
  let spec := mkApp4 (mkConst ``Exact) W N E p
  let h0 : Index.Build.Value := ⟨mkConst ``beginAt,mkApp4 (mkConst ``initial) W N E p⟩
  let mut out := #[h0]
  for i in [:n-1] do
    let some q := out[i]? | throwError "missing prefix {i}"
    let r ← specialize (Name.num (name ++ `at) i) stage
      (mkConst (revName planName i)) e.toNat n i xs[i]!
      (mkConst (Name.num rows i))
    let label := Name.num (name ++ `prior) (i+1)
    let h := mkApp9 (mkConst ``successor) W N E p (nat i) q.data r.data q.proof r.proof
    let x ← Index.Build.certified label (mkConst ``Step) (mkApp spec (nat (i+1)))
      (mkApp2 (mkConst ``join) q.data r.data) h
    out := out.push x
  return out

def rowProof (W N S E p : Expr) (i : Nat) (q : Index.Build.Value) : Expr :=
  mkAppN (mkConst ``checked) #[W,N,S,E,p,nat i,q.data,trueRefl,q.proof,trueRefl]

def certify (name rows : Name) (n : Nat) (s e : Int) (A : Array Nat)
    (only : Option (Array Nat) := Option.none) : CoreM Unit := do
  let started ← IO.monoMsNow
  if A.size != n || n == 0 || n > 1024 || e < 0 then throwError "invalid dimensions"
  let .ok xs := Gram.Generation.propose A s | throwError "factor proposal failed on matrix {name}"
  let t1 ← IO.monoMsNow
  let p ← plan (name ++ `plan) xs
  let hs ← history name rows n e xs p
  let t2 ← IO.monoMsNow
  IO.println s!"{name} proposed {n} lines in {t1-started}ms and checked the prefixes in {t2-t1}ms"
  (← IO.getStdout).flush
  let W := mkConst rows
  let H := mkApp (mkConst ``TrackPower.Dense.lane) W
  let N := nat n
  let S := Gram.Generation.signed s
  let E := Gram.Generation.signed e
  let f := mkApp5 (mkConst ``row) H N S E p
  if let some subset := only then
    for i in subset do
      let ti ← IO.monoMsNow
      let hb ← IO.getNumHeartbeats
      let some hi := hs[i]? | throwError "index out of range"
      prove (Name.num (name ++ `row) i) (eqTrue (mkApp f (nat i))) (rowProof W N S E p i hi)
      IO.println s!"{name} row {i} in {(← IO.monoMsNow)-ti}ms, {(← IO.getNumHeartbeats)-hb} heartbeats"
    return
  -- Share the fixed part of the triangular test across adjacent rows.
  let mut proof := mkApp (mkConst ``Gram.allEmpty) f
  for i in [:n] do
    let some hi := hs[i]? | throwError "missing row {i}"
    proof := mkApp4 (mkConst ``Gram.extend) f (nat i) proof (rowProof W N S E p i hi)
    if i % 8 == 7 then
      let group := Name.num (name ++ `through) i
      prove group (eqTrue (mkApp2 (mkConst ``Gram.allBelow) f (nat (i+1)))) proof
      proof := mkConst group
    if i % 64 == 63 then
      IO.println s!"{name} rows {i+1}/{n}, {(← IO.monoMsNow)-started}ms"
      (← IO.getStdout).flush
  let ok := mkApp7 (mkConst ``valid) H N S E p trueRefl proof
  prove (name ++ `valid) (eqTrue (mkApp5 (mkConst ``Gram.verify) H N S E p)) ok
  IO.println s!"{name} verified {n} × {n} Gram test in {(← IO.monoMsNow)-started}ms"
  (← IO.getStdout).flush

def replay (name : Name) : CoreM Unit := do
  let label := name ++ `rows
  let mut out := #[]
  for i in [:830] do
    let v ← Index.Build.readDefinition (Name.num label i)
    out := out.push (← Build.untag v)
  certify (name ++ `test) label 830 (2^45) (2^32) out

end TrackMidpoint.GramPrefix.Generation
