module
public import EndpointAudit.Verify
import all EndpointAudit.Verify
@[expose] public section


namespace SPA.ThreeBox

abbrev Box := Array I

def cutoff : Nat := 768
def span : Nat := 16 * cutoff
def capI := rat 14 3
def tailC := rat 11 6

def lowerPt (a : I) : I := if ok a then ⟨a.lo,a.lo⟩ else invalid
def upperPt (a : I) : I := if ok a then ⟨a.hi,a.hi⟩ else invalid
def endpoints (a b : I) : I := if ok a && ok b then ⟨a.lo,b.hi⟩ else invalid
def minI (a b : I) : I := if ok a && ok b then ⟨min a.lo b.lo,min a.hi b.hi⟩ else invalid
def mid (x : I) : I := overNat (add (lowerPt x) (upperPt x)) 2
def radius (x : I) : I := overNat (sub (upperPt x) (lowerPt x)) 2
def signedScale (a : I) (s : Int) : I := if s ≥ 0 then scale a s.toNat else neg (scale a s.natAbs)

structure Interp where
  l : Nat
  u : Nat
  prior : Nat
  fromLeft : Nat
  fromRight : Nat
  length : Nat
  curvature : I
  deriving Inhabited

/-- Linear interpolation at h between consecutive stored orders i,j.
    For any moment sequence m, its secant exceeds m_h by at most
    curvature * m_p, with p a stored order <= i/2. -/
def interpolationTo (hs : Array Nat) (maxOrder : Nat) : Array Interp := Id.run do
  let mut seg := #[]
  let mut u := 0
  let mut prior := 0
  for h in [1:maxOrder+1] do
    -- At most hs.size increments are possible.
    for _ in [:hs.size] do
      if u+1 < hs.size && hs[u]! < h then u := u+1 else break
    let l := if hs[u]! = h then u else u-1
    let i := hs[l]!
    let j := hs[u]!
    -- At most hs.size increments are possible.
    for _ in [:hs.size] do
      if prior+1 < hs.size && hs[prior+1]! ≤ i/2 then prior := prior+1 else break
    let c := if i=j then zero else rat ((h-i)*(j-h)) (2*(i-hs[prior]!)^2)
    if i=j then seg := seg.push ⟨l,u,prior,1,0,1,c⟩
    else seg := seg.push ⟨l,u,prior,j-h,h-i,j-i,c⟩
  return seg

def interpolation (hs : Array Nat) := interpolationTo hs cutoff

def interpolated (b : Box) (v : Interp) : I :=
  if v.l=v.u then b[v.l]! else
  let value := overNat (add (scale b[v.l]! v.fromLeft) (scale b[v.u]! v.fromRight)) v.length
  let err := mul v.curvature (upperPt b[v.prior]!)
  if ok err then cap (add value ⟨-err.hi,0⟩) 0 unit else invalid

structure Node where
  coeff : Array I
  curv : Array I
  tail : I
  weights : Array I
  deriving Inhabited

structure Mode where
  nodes : Array Node
  high : Array I
  deriving Inhabited

/-- (h-z) a_h/(h+1) at z=n/2+i*j/8, using only integer scalings. -/
def nextCoeff (a : PairI) (h n j : Nat) : PairI :=
  let realFactor := (8*h : Int) - 4*(n : Int)
  let divisor := 8*(h+1)
  ⟨overNat (add (signedScale a.re realFactor) (scale a.im j)) divisor,
   overNat (sub (signedScale a.im realFactor) (scale a.re j)) divisor⟩

set_option backward.do.legacy true in
def kernelsFor (hs : Array Nat) (seg : Array Interp) (maxMode lowIndex : Nat) : Array Mode := Id.run do
  let mut gs0 := #[zero]
  let mut gs1 := #[whole 2]
  for j in [1:513] do
    let u := decayGrid[2*j]!
    let u2 := mul u u
    gs0 := gs0.push (divPos (scale u 4) (mul (rat j 8) (sub one u2)))
    gs1 := gs1.push (divPos (scale u 4) (add one u2))
  let mut special := #[]
  let mut harmonic := zero
  for h in [1:seg.size+1] do
    if seg[h-1]!.l = seg[h-1]!.u then special := special.push (neg (divPos (overNat harmonic 16) pi))
    harmonic := add harmonic (rat 1 h)
  let mut table := #[]
  for n in [:maxMode+1] do
    let g := if n%2=0 then gs0 else gs1
    let mut nextG := #[]
    let mut nodes := #[]
    let mut high := Array.replicate hs.size zero
    for j in [:513] do
      let low := j ≤ lowIndex
      let gw := overNat g[j]! (if j=0 then 32 else 16)
      let mut coeff := Array.replicate (if low then hs.size else 0) zero
      let mut curv := Array.replicate (if low then hs.size else 0) zero
      let mut weights := #[]
      let mut a : PairI := ⟨one,zero⟩
      for h in [:seg.size] do
        a := nextCoeff a h n j
        let piece := seg[h]!
        if piece.l=piece.u then
          let w := if j=0 && n=0 then special[piece.l]! else mul gw (scale a.re (h+1))
          if low then
            weights := weights.push w
            coeff := coeff.modify piece.l (add · a.re)
          else
            let v : I := if ok w then ⟨min 0 w.lo,max 0 w.hi⟩ else invalid
            high := high.modify piece.l (add · v)
        else if low then
          let v := overNat a.re piece.length
          coeff := coeff.modify piece.l (add · (scale v piece.fromLeft))
          coeff := coeff.modify piece.u (add · (scale v piece.fromRight))
          curv := curv.modify piece.prior (add · (mul (absI a.re) piece.curvature))
      if low then
        nodes := nodes.push ⟨coeff,curv,add (absI a.re) (absI a.im),weights⟩
      let next := if j=0 && n=0 then recipPos pi
                  else mul g[j]! (rat (16*n*n+j*j) (64*(n+1)*(n+2)))
      nextG := nextG.push next
    table := table.push ⟨nodes,high⟩
    if n%2=0 then gs0 := nextG else gs1 := nextG
  return table

def kernels (hs : Array Nat) (seg : Array Interp) := kernelsFor hs seg 24 96

def aliasFactor : I :=
  let d := expNeg (neg (scale pi 8))
  divPos d (sub one d)

def constantsOK : Bool :=
  let hf := mul (rat (9*cutoff*25*96^24) (64*factorial 24)) (expNeg (neg (scale pi 32)))
  below hf (rat 1 (10^13)) &&
  2*(4*64^2+24^2)*4 ≤ 9*(4*64^2) &&
  below (rat 23 64) (sub (overNat pi 2) (rat 1 2)) &&
  12^2 ≤ 2*cutoff+1 && 24/2 ≤ cutoff && below (scale ln2 4) (whole 3)

end SPA.ThreeBox
