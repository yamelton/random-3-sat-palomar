module
public import GlobalAudit.PivotLoop
import all GlobalAudit.PivotLoop
@[expose] public section
set_option backward.do.legacy true


namespace SPA.Global
open ThreeBox

structure SpectralInput where
  upper : Array Int
  lower : Array Int
  tail : Int
  meshError : I

def spectralInput (k : Nat) (b : MomentBounds) : Option SpectralInput := do
  guard (b.lower.size=headSize && b.upper.size=headSize && ok b.tail && 0≤b.tail.lo)
  let mut low := #[]
  let mut high := #[]
  let mut ey2 := b.tail
  let mut harmonic := zero
  for h in [1:headSize+1] do
    let l := powI b.lower[h-1]! (k-1)
    let u := powI b.upper[h-1]! (k-1)
    guard (ok l && ok u && 0≤l.lo && l.lo≤u.hi)
    low := low.push l.lo
    high := high.push u.hi
    ey2 := add ey2 (overNat (scale (mul harmonic u) 2) h)
    harmonic := add harmonic (rat 1 h)
  guard (ok ey2)
  return ⟨high,low,b.tail.hi,upperPt (overNat ey2 (8*mesh^2))⟩

/-- Every individual coefficient is replaced by its upper endpoint before
    testing its sign. Products are summed exactly in units of 2^-768. -/
def nodeUpper (caps : SpectralInput) (c : CoeffNode) : I := Id.run do
  let mut total := c.tailMod*caps.tail
  for i in [:c.reUpper.size] do
    let a := c.reUpper[i]!
    total := total + a*(if a≥0 then caps.upper[i]! else caps.lower[i]!)
  let v := ceilDiv total unit
  return ⟨v,v⟩

def transformedDamping (sigma tau rate y : I) : I :=
  let psi := expNeg (mul rate (minI zero y))
  divPos (mul (sub sigma tau) psi) (sub sigma (mul tau psi))

def excessBox (k : Nat) (b : MomentBounds) (A tau : I) (i : Nat) : I :=
  sub (mul A (powI b.upper[i]! (k-2))) tau

def extendActive (w : Nat → I) (i : Nat) (coords : Box) : Option Box := do
  guard (ok (w i))
  if (w i).hi>0 then
    guard (i=coords.size)
    return coords.push (upperPt (w i))
  return coords

def activeSizeOK (k dim : Nat) : Bool := match k with
    | 3 => 12≤dim && dim≤15
    | 4 => 6≤dim && dim≤17
    | 5 => dim==14
    | _ => false
def positiveBlock (k : Nat) (b : MomentBounds) (A tau : I) : Option Box := do
  let limit := mul A (powI (overNat (sub b.cap one) (2*(headSize+1))) (k-2))
  guard (atMost limit tau)
  let coords ← forIn [:headSize] (#[]:Box) (fun i s => (extendActive (excessBox k b A tau) i s).map ForInStep.yield)
  guard (activeSizeOK k coords.size)
  return coords

/-- Eliminate one pivot at a time, recording the least lower endpoint.
The input lists the entries of a symmetric matrix in lower triangular order. -/
def leastPivot (dim : Nat) (matrix : Box) (floor : I) : Option I :=
  triangularPivots dim matrix floor

structure GramResult where
  k : Nat
  first : Nat
  last : Nat
  dampRate : I
  weightRate : I
  dim : Nat
  least : I
  deriving Inhabited

structure CellTerm where
  bound : I
  row : Box
  deriving Inhabited

structure ModeTerm where
  diff : I
  gram : Box
  cells : Array CellTerm
  deriving Inhabited

def dampingAtZero (sigma tau rate : I) (values : Box) : Option I := do
  let s := transformedDamping sigma tau rate values[0]!
  guard (ok s)
  return upperPt s

def cellTerm (sigma tau rate sn meshError : I) (t : ModeTables) (values : Box)
    (i : Nat) : Option CellTerm := do
  let y := add (maxI values[i]! values[i+1]!) meshError
  let f := transformedDamping sigma tau rate y
  let bound := overNat (mul (sub sn f) t.weight[i]!) mesh
  guard (ok bound)
  return ⟨bound,t.averages[i]!⟩

def modeTerm (sigma tau rate sn base meshError : I) (t : ModeTables) (values : Box) : Option ModeTerm := do
  let cells ← tabulateM t.averages.size (cellTerm sigma tau rate sn meshError t values)
  return ⟨sub sn base,t.gram,cells⟩

def initialEntry (sigma tau base : I) (active : Box) (r c : Nat) : I :=
  if r=c then sub (divPos (sub sigma tau) (scale active[r]! (r+1))) (overNat base (r+1)) else zero

def addCellTerm (r c : Nat) (entry : I) (t : CellTerm) : I :=
  if t.bound.lo>0 then add entry (mul (mul (lowerPt t.bound) t.row[r]!) t.row[c]!) else entry

def addModeTerm (r c : Nat) (entry : I) (t : ModeTerm) : I :=
  let e := sub entry (mul t.diff t.gram[triangle r c]!)
  t.cells.foldl (addCellTerm r c) e

def checkedMatrix (sigma tau base : I) (active : Box) (modes : Array ModeTerm) : Box :=
  triangleTable (fun r c => modes.foldl (addModeTerm r c) (initialEntry sigma tau base active r c)) active.size

def gramTest (k : Nat) (b : MomentBounds) (tables : Array ModeTables)
    (sigma tau dampRate weightRate : I) : Option GramResult := do
  let caps ← spectralInput k b
  let A := overNat (scale weightRate (k*(k-1))) 2
  let active ← positiveBlock k b A tau
  let dim := active.size
  let rate := scale dampRate k
  guard (pos tau && below tau sigma && pos rate && tables.size=9)
  let sums := tables.map (fun t => t.nodes.map (nodeUpper caps))
  let zeroBounds ← tabulateM tables.size (fun n => dampingAtZero sigma tau rate sums[n]!)
  let base := zeroBounds[8]!
  let modes ← tabulateM 8 (fun n => modeTerm sigma tau rate zeroBounds[n]! base caps.meshError tables[n]! sums[n]!)
  let matrix := checkedMatrix sigma tau base active modes
  let floor := rat (if k=3 then 44 else if k=4 then 35 else 23) 1000
  let p ← leastPivot dim matrix floor
  return ⟨k,b.first,b.last,dampRate,weightRate,dim,p⟩

def gramFamily (k : Nat) : Option (Array GramResult) := do
  guard (k=3 || k=4 || k=5)
  let tau := rat 1 (if k=3 then 2 else if k=4 then 10 else 50)
  let q := qBound k
  let tables ← fourierTables (if k=3 then 12 else 8) (if k=3 then 15 else if k=4 then 17 else 14)
  if k=5 then
    let b := boundsFive
    let sigma := mul q (divPos (scale (mul b.left b.right) 4) (powI (add b.left b.right) 2))
    return #[← gramTest k b tables sigma tau b.left b.left, ← gramTest k b tables sigma tau b.right b.right]
  let ds ← panelFamily k
  let stride := if k=3 then 10 else 1
  let mut out := #[]
  for i in [:ds.size/stride] do
    let b ← boundsGroup ds (i*stride) stride
    out := out.push (← gramTest k b tables q tau b.left b.right)
  return out

end SPA.Global
