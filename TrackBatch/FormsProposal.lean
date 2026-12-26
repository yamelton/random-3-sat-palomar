module
public import TrackBatch.FormsBase
import all TrackBatch.FormsBase
public import TrackMidpoint.Export
import all TrackMidpoint.Export
@[expose] public section


/-! Candidate data for the reduced 10 × 10 forms. This code only proposes
natural number literals. The separate replay proves that they agree with
all the original signed operations, including Euclidean divisions. -/
namespace TrackBatch.Forms.Generation
open Lean Index.Build TrackPower

set_option maxHeartbeats 150000
set_option maxRecDepth 8192

def candidates (tag : String) := Name.str `TrackBatch.Forms ("form" ++ tag)
def prices (tag : String) := (Name.str `TrackPower ("W" ++ tag)) ++ `prices

/-- The maximum active width is emitted beside the price words.
The proof of every row separately checks that the price word fits. -/
def priceWidth (tag : String) (limit : Nat) : CoreM Nat := do
  let name := (Name.str `TrackPower ("W" ++ tag)) ++ `priceWidth
  let n ← readRaw (← readDefinition name)
  unless 0 < n && n ≤ limit do throwError "Invalid price width {n} for window {tag}"
  return n

def proposal (tag : String) (data : Array Nat) : CoreM Unit := do
  let name := candidates tag
  let N := mkConst ``Nat
  let mut vs := #[]
  for i in [:data.size] do
    let entry := payload name i
    define entry N (nat data[i]!)
    vs := vs.push (⟨mkConst entry,trueRefl⟩ : Value)
  let value ← assemble N (mkConst ``True) vs 0 0 vs.size
  let words := name ++ `words
  define words (natTo N) value.data
  define name (natTo (natTo (natTo N))) (mkApp (mkConst ``formAt) (mkConst words))

def rearRows (n : Nat) : CoreM (Array (Nat × Nat)) := do
  let mut rows := #[]
  for i in [0:(n+199)/200] do
    let mut list ← readDefinition (TrackMidpoint.Build.compactBlock true i)
    for _ in [:200] do
      if rows.size == n then break
      unless list.isAppOfArity ``List.cons 3 do throwError "missing rear row"
      let #[_,_,re,im] := list.appFn!.appArg!.getAppArgs | throwError "expected packed beam"
      let x ← readRaw re.appFn!.appArg!
      let y ← readRaw im.appFn!.appArg!
      rows := rows.push (x,y)
      list := list.appArg!
  return rows

def scalar (e m i : Nat) :=
  if i%2 == 0 then Dense.digit 128 e (i/2) else 2^48 - Dense.digit 128 m (i/2)

def radii (rad : Nat → Nat) : Array Nat := (Array.range 91).map rad

def buildRight (v : Array Nat) (e m : Nat) : Nat × Nat := Id.run do
  let mut a := 0
  let mut b := 0
  for j in [:91] do
    let k := 90-j
    let r := v[k]!
    let x := Dense.digit 128 e k
    let y := Dense.digit 128 m k
    a := (a <<< 160)+(2^102 + x*r - 2^47*r)
    b := (b <<< 160)+(2^102 + 2^47*r - y*r)
  return (a,b)

def tiles91 := ((1<<<(160*91))-1)/((1<<<160)-1)

def candidateHalf (a z : Nat) :=
  let num := a*z+(2^149+2^154)*tiles91 - (2^47*z+(2^102*a)*tiles91)
  let shifted := (num>>>97) &&& ((2^63-1)*tiles91)
  shifted - ((2^57-2^42)*tiles91)

def sheet (v : Array Nat) (e m : Nat) : Nat := Id.run do
  let (x,y) := buildRight v e m
  let mut s := 0
  for i in [:10] do
    let a := scalar e m (9-i)
    s := (s <<< (182*80)) + (candidateHalf a x + (candidateHalf a y <<< 80))
  return s

def fused (sheets : Array Nat) (p : Nat) := Id.run do
  let mut z := 0
  let mut price := p
  for start in [0:(sheets.size+99)/100] do
    if price == 0 then break
    let mut t := price &&& ((1<<<3200)-1)
    for i in [100*start:min sheets.size (100*start+100)] do
      let a := t &&& 4294967295
      if a != 0 then z := z+a*sheets[i]!
      t := t>>>32
    price := price>>>3200
  return z

def tile86 := ((1<<<(160*86))-1)/((1<<<160)-1)

def parity (z : Nat) := z &&& ((2^80-1)*tile86)

def raw86 (z u : Nat) := ((z*u) >>> (160*85)) &&& (2^160-1)

def row (z i : Nat) := (z >>> (80*(182*i+10))) &&& (2^(80*172)-1)

def reverseRow (z : Nat) := Id.run do
  let mut y := z
  for i in [:8] do
    let d := 80 * (2^i)
    let mask := ((1<<<(80*256))-1)/((1<<<d)+1)
    y := ((y &&& mask) <<< d) + ((y >>> d) &&& mask)
  return y >>> (80*84)

def reduced (f p z : Nat) : Nat := Id.run do
  let off := (p%(2^32-1))*(2^42)
  let a := (Array.range 10).map (row z)
  let b := a.map reverseRow
  let u := 2^59*(1000000-f)
  let mut out := 0
  for l in [:100] do
    let k := 99-l
    let i := k/10
    let j := k%10
    let x := a[i]!
    let y := b[j]!
    let t := raw86 (parity x) (parity (y>>>80)) + raw86 (parity (x>>>80)) (parity y)
    let inner : Int := (t+172*off*off : Nat) - ((x%(2^80-1)+y%(2^80-1))*off : Nat)
    let cell := Dense.digit 80 z (i*182+j)
    let mixed : Int := 2*((cell:Int) - off)
    let d : Int := if i == j then 2^59*u else 0
    let num : Int := 100000*mixed*u + 100010*1000000*(4*inner)+d
    let val : Int := num*(2^46)/(100000*2^59*u) + 2^63
    out := (out <<< 64) + val.toNat
  return out

def evaluate (tag : String) (r s f : Nat) (rad : Nat → Nat) : CoreM Unit := do
  let s ← priceWidth tag s
  let t ← IO.monoMsNow
  let rows ← rearRows s
  let v := radii rad
  let terms := rows.map fun (e,m) => sheet v e m
  let t1 ← IO.monoMsNow
  let mut out := #[]
  let empty := reduced f 0 0
  for i in [:r] do
    let p ← readRaw (← readDefinition (Name.num (prices tag) i))
    out := out.push (if p == 0 then empty else reduced f p (fused terms p))
  let t2 ← IO.monoMsNow
  proposal tag out
  IO.println s!"window {tag}, {r} × {s} candidates, sheet {t1-t} ms, reduction {t2-t1} ms, literals {(← IO.monoMsNow)-t2} ms"
  (← IO.getStdout).flush

end TrackBatch.Forms.Generation
