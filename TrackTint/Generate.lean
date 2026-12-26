module
public import TrackBatch.CertificateWord
public import TrackTint.Fit
import all TrackTint.Fit
@[expose] public section


/-!
Propose the packed row words from the integer centers. These generators
are outside the proof. A proposed word is only useful after kernel
checks of every coefficient and the word-length bound.
-/
namespace TrackTint.Build
open ThreeSat ThreeSat.Enclosure Lean

def realColumn (K : Nat) (p : Weighted) : Array Nat := Id.run do
  let mut y : Array Int := #[D]
  let mut out : Array Nat := #[]
  let x := (Phase.half p.2).mid
  let w := (p.1:Int)*p.2.2
  for j in [0:K] do
    if j > 0 then
      let z := y[j/2]!
      let q := z*z/D
      y := y.push (if j%2 = 0 then q else q*x/D)
    let t := (y[j]!*w + (F:Int)/2)/(F:Int)
    out := out.push (t+2*(A:Int)).toNat
  return out

def imagColumn (N K : Nat) (p : Weighted) : Array Nat := Id.run do
  let mut y : Array (Int × Int) := #[(D,0)]
  let mut out : Array Nat := #[]
  let b := Phase.turn N p.2
  let u := b.re.mid
  let v := b.im.mid
  for k in [0:K] do
    if k > 0 then
      let (x,z) := y[k/2]!
      let r := x*x/D - z*z/D
      let s := 2*(x*z/D)
      y := y.push (if k%2 = 0 then (r,s) else (r*u/D-s*v/D,s*u/D+r*v/D))
    let t := (y[k]!.1 + (G:Int)/2)/(G:Int)
    out := out.push (t+(A:Int)).toNat
  return out

def proposed (N K : Nat) (positions : Array Weighted) : Array Nat := Id.run do
  let rows := if N = 0 then positions.map (realColumn K) else positions.map (imagColumn N K)
  let mut out : Array Nat := #[]
  let n := positions.size
  for k in [0:K] do
    let mut z := 0
    for b in [0:(n+31)/32] do
      let mut chunk := 0
      let first := b*32
      let len := min 32 (n-first)
      for j in [0:len] do
        let i := if N = 0 then n-1-(first+j) else first+j
        let coeffs := rows.getD i #[]
        chunk := Nat.add (Nat.shiftLeft chunk W) (coeffs.getD k 0)
      z := Nat.add (Nat.shiftLeft z (W*len)) chunk
    out := out.push z
  return out

def save (nm : Name) (words : Array Nat) : CoreM Unit := do
  let nt := mkConst ``Nat
  let ty := mkApp (mkConst ``List [.zero]) nt
  let mut l := mkApp (mkConst ``List.nil [.zero]) nt
  for i in [0:words.size] do
    let k := words.size-1-i
    let n := Name.num nm k
    defineWord n (TrackBatch.CertificateWord.encode words[k]!)
    l := mkApp3 (mkConst ``List.cons [.zero]) nt (mkConst n) l
  addDecl (.defnDecl {
    name:=nm, levelParams:=[], type:=ty, value:=l, hints:=.regular 24, safety:=.safe})

def propose (N K : Nat) (nm pr : Name) : CoreM Unit := do
  let t ← IO.monoMsNow
  let h ← IO.getNumHeartbeats
  let words := proposed N K (upper Reference.atoms).toArray
  save nm words
  prove pr (mkApp (mkConst ``TrackTint.validWord) (mkConst nm)) K 16
  IO.println s!"Proposed matrix N={N}, {M} × {K} in {(← IO.monoMsNow)-t} ms, {(← IO.getNumHeartbeats)-h} raw heartbeats."

end TrackTint.Build
