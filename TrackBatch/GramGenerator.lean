module
public import TrackBatch.Gram
import all TrackBatch.Gram
public import TrackBatch.Index
import all TrackBatch.Index
@[expose] public section


/-! Witness generation for packed Gram replay. The proposal algorithm
runs in the interpreter and is deliberately outside the trusted base.
Every row test is proved by kernel conversion on the actual matrix. -/
namespace TrackBatch.Gram.Generation
open Lean ThreeSat.Linear TrackBatch.Index.Build

def input (rows : Array Nat) (i j : Nat) : Int :=
  ((((rows[i]! >>> (64*j)) &&& 18446744073709551615 : Nat) : Int)) - code

structure Prior where
  rev : Nat
  total : Nat
  diagonal : Int
  deriving Inhabited

def propose (rows : Array Nat) (s : Int) : Except String (Array Line) := do
  let n := rows.size
  let mut result := #[]
  let mut priors : Array Prior := #[]
  for i in [:n] do
    let mut f := 0
    let mut r := 0
    let mut t := 0
    for j in [:i] do
      let q := priors[j]!
      let u := Radix.inner 96 j bias bias ⟨f,t⟩ ⟨q.rev,q.total⟩
      let d := q.diagonal
      let z := (input rows i j - u + d/2)/d
      if z < -(bias:Int) || z ≥ (bias:Int) then
        throw s!"factor entry outside the supported range at ({i},{j})"
      let a := (z+bias).toNat
      f := f + (a <<< (96*j))
      r := (r <<< 96) + a
      t := t+a
    let u := Radix.inner 96 i bias bias ⟨f,t⟩ ⟨r,t⟩
    let d := pivot (input rows i i - s - u) 8
    if d ≤ 0 || d ≥ (bias:Int) then
      throw s!"invalid pivot {d} at row {i}"
    priors := priors.push ⟨r,t,d⟩
    let a := (d+bias).toNat
    f := f + (a <<< (96*i))
    r := (r <<< 96) + a
    t := t+a
    let k := n-i-1
    let pad := (((1 <<< (96*k)) - 1) / ((1 <<< 96)-1))*bias
    let v : Line := ⟨f + (pad <<< (96*(i+1))), (r <<< (96*k))+pad, t+k*bias⟩
    result := result.push v
  return result

def signed : Int → Expr
  | .ofNat n => mkApp (mkConst ``Int.ofNat) (nat n)
  | .negSucc n => mkApp (mkConst ``Int.negSucc) (nat n)

def line (l : Line) := mkApp3 (mkConst ``Line.mk) (nat l.word) (nat l.rev) (nat l.total)

def eqTrue (e : Expr) := mkApp3 (mkConst ``Eq [.succ .zero]) (mkConst ``Bool) e (bool true)

partial def balance (ty : Expr) (xs : Array Expr) (lo len : Nat) : CoreM Expr := do
  if len == 0 then throwError "empty input segment"
  if len == 1 then
    let some v := xs[lo]? | throwError "invalid segment index {lo}"
    return mkApp2 (mkConst ``Index.fixed) ty v
  let m := len/2
  let x ← balance ty xs lo m
  let y ← balance ty xs (lo+m) (len-m)
  return mkApp4 (mkConst ``Index.branch) ty (nat (lo+m)) x y

def makePlan (name : Name) (xs : Array Line) : CoreM Expr := do
  let ty := mkConst ``Line
  let mut lines := #[]
  for i in [:xs.size] do
    let l := Name.num name i
    define l ty (line xs[i]!)
    lines := lines.push (mkConst l)
  define name (natTo ty) (← balance ty lines 0 lines.size)
  return mkConst name

/-- Add `name.plan`, `name.valid`, and theorem `name` for the supplied
matrix expression H. Each row literal in rows uses 64-bit little-endian
digits with an additive bias of 2^63. -/
def generate (name : Name) (H : Expr) (n : Nat) (s e : Int) (rows : Array Nat) :
    CoreM Unit := do
  let started ← IO.monoMsNow
  if rows.size != n || n == 0 || n >= 4096 || e < 0 then
    throwError "invalid Gram replay dimensions"
  let .ok xs := propose rows s | throwError "factor proposal failed on matrix {name}"
  let plan ← makePlan (name ++ `plan) xs
  let nn := nat n
  let ss := signed s
  let ee := signed e
  let f := mkApp5 (mkConst ``rowOK) H nn ss ee plan
  let mut proof := mkApp (mkConst ``allEmpty) f
  let mut nextPrint := started + 30000
  for i in [:n] do
    let row := Name.num (name ++ `row) i
    prove row (eqTrue (mkApp f (nat i))) trueRefl
    proof := mkApp4 (mkConst ``extend) f (nat i) proof (mkConst row)
    if i % 32 == 31 then
      let group := Name.num (name ++ `through) i
      prove group (eqTrue (mkApp2 (mkConst ``allBelow) f (nat (i+1)))) proof
      proof := mkConst group
    let now ← IO.monoMsNow
    if now ≥ nextPrint then
      IO.println s!"{name} rows {i+1}/{n}, {now-started} ms"
      (← IO.getStdout).flush
      nextPrint := now + 30000
  let valid := name ++ `valid
  let ok := mkApp7 (mkConst ``combine) H nn ss ee plan trueRefl proof
  prove valid (eqTrue (mkApp5 (mkConst ``verify) H nn ss ee plan)) ok
  let goal := mkApp4 (mkConst ``ThreeSat.Linear.check) nn (mkApp (mkConst ``decode) H) ss ee
  prove name (eqTrue goal) (mkApp6 (mkConst ``replay) H nn ss ee plan (mkConst valid))
  IO.println s!"{name} verified {n} × {n} Gram test in {(← IO.monoMsNow)-started} ms"
  (← IO.getStdout).flush

end TrackBatch.Gram.Generation
