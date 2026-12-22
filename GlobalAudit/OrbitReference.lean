module
public import GlobalAudit.Orbit
import all GlobalAudit.Orbit
public import EndpointAudit.MomentQuadrature
import all EndpointAudit.MomentQuadrature
@[expose] public section


namespace SPA.Global.Reference
open ThreeBox

def coefficientRow (n j : Nat) : Nat → Array PairI
  | 0 => #[⟨one,zero⟩]
  | h+1 => let c := coefficientRow n j h; c.push (nextCoeff c[h]! h n j)

def basisTerm (s : Interp) (a : I) (r : Nat) :=
  if s.l=s.u then (if s.l=r then a else zero)
  else if s.l=r then scale (overNat a s.length) s.fromLeft
  else if s.u=r then scale (overNat a s.length) s.fromRight else zero

def curveTerm (s : Interp) (a : I) (r : Nat) :=
  if s.l≠s.u && s.prior=r then mul (absI a) s.curvature else zero

def orbitWeight (n j : Nat) (cs : Array PairI) (r : Nat) :=
  let h := orders[r]!
  if n=0 && j=0 then neg (divPos (overNat (MomentQuadrature.harmonic (h-1)) 16) pi)
  else mul (overNat (SiteQuadrature.weight n (2*j)) (if j=0 then 32 else 16)) (scale cs[h]!.re h)

def node (n j : Nat) : Node :=
  let c := coefficientRow n j 256
  let span (f : Interp → I → Nat → I) := Array.ofFn fun r : Fin 64 =>
    SiteQuadrature.sum 256 (fun h => f segments[h]! c[h+1]!.re r.val)
  ⟨span basisTerm,span curveTerm,add (absI c[256]!.re) (absI c[256]!.im),
   Array.ofFn (fun r : Fin 64 => orbitWeight n j c r)⟩

def nodes := Array.ofFn fun i : Fin 1235 => node (i.val/65) (i.val%65)

def signedBand (w : I) : I := ⟨min 0 w.lo,max 0 w.hi⟩
def highRow (n : Nat) : Array I :=
  let rows := Array.ofFn fun j : Fin 448 =>
    let c := coefficientRow n (j.val+65) 256
    Array.ofFn (fun r : Fin 64 => signedBand (orbitWeight n (j.val+65) c r.val))
  Array.ofFn (fun r : Fin 64 => SiteQuadrature.sum 448 fun j => rows[j]![r.val]!)

def refA (j i : Nat) := nodes[i]!.coeff[j]!
def refC (j i : Nat) := nodes[i]!.curv[j]!
def refW (j r : Nat) := nodes[j]!.weights[r]!
def refJ (j i : Nat) := mul (refW j (i/24)) (refA (i%24) j)

def pieces (p i : Nat) := (p >>> (laneBits*i)) &&& (laneBase-1)

def entryFits (m : PackedMap) (j i : Nat) (x : I) : Bool :=
  let c := Int.ofNat (pieces m.packed[j]! i)+m.shifts[j]!
  let endpoints := toFine ⟨c-m.coeffError,c+m.coeffError⟩
  ok x && decide (endpoints.lo≤x.lo ∧ x.hi≤endpoints.hi)

def span (m : PackedMap) (j : Nat) : Nat :=
  (List.range m.rows).foldl (fun v i => max v (pieces m.packed[j]! i)) 0
def mapTest (m : PackedMap) (nr nc : Nat) (f : Nat → Nat → I) : Bool :=
  m.rows=nr && m.packed.size=nc && m.shifts.size=nc &&
    (List.range nc).all (fun j => decide (m.packed[j]! < (1 <<< (laneBits*nr))) &&
      (List.range nr).all (fun i => entryFits m j i (f j i))) &&
    decide (((List.range nc).map (span m)).sum≤m.rangeSum)

def fineInside (g : Grid) (x : I) := ok x && decide ((toFine g).lo≤x.lo ∧ x.hi≤(toFine g).hi)

def modeTest (m : OrbitMatrices) (n : Nat) :=
  let row := highRow n
  (List.range 64).all (fun r => fineInside (toGrid m.high[n]![r]!) row[r]!)

def otherTest (m : OrbitMatrices) :=
  decide (m.tail.size=1235 ∧ m.high.size=19 ∧ m.remainder.size=64) &&
  (List.range 1235).all (fun i => ok nodes[i]!.tail && decide (nodes[i]!.tail.hi≤(toFine (grPoint m.tail[i]!)).hi)) &&
  (List.range 19).all (modeTest m) &&
  (List.range 64).all (fun r => let t := add (scale aliasFactor (20*(orders[r]!+14))) (rat 1 (10^13))
                               decide (t.hi≤(toFine (grPoint m.remainder[r]!)).hi))

def audit (m : OrbitMatrices) (part : Nat) : Bool :=
  match part with
  | 0 => mapTest m.coeff 1235 64 refA
  | 1 => mapTest m.absCoeff 1235 64 (fun j i => absI (refA j i))
  | 2 => mapTest m.curvature 1235 64 refC
  | 3 => mapTest m.weights 64 1235 refW
  | 4 => mapTest m.absWeights 64 1235 (fun j i => absI (refW j i))
  | 5 => mapTest m.products 1536 1235 refJ
  | _ => otherTest m

def certified (part : Nat) : Bool :=
  match orbitMatrices with | none => false | some m => audit m part

end SPA.Global.Reference
