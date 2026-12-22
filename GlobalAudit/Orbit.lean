module
public import GlobalAudit.Panels
import all GlobalAudit.Panels
public import GlobalAudit.Packed
import all GlobalAudit.Packed
@[expose] public section


namespace SPA.Global
open ThreeBox

def orbitConstants : Bool :=
  let hf := mul (rat (9*256*19*96^18) (64*factorial 18)) (expNeg (neg (scale pi 32)))
  panelConstants && gridExpValid && below hf (rat 1 (10^13)) &&
    8*(4*64^2+18^2) ≤ 9*(4*64^2) && below (rat 17 64) (sub (overNat pi 2) (rat 1 2)) &&
    8^2 ≤ 2*256+1 && 18 ≤ 2*256

structure OrbitMatrices where
  coeff : PackedMap
  absCoeff : PackedMap
  curvature : PackedMap
  tail : Array Int
  weights : PackedMap
  absWeights : PackedMap
  products : PackedMap
  high : Array Box
  remainder : Array Int

def orbitMatrices : Option OrbitMatrices := do
  guard orbitConstants
  let modes := kernelsFor orders segments 18 64
  guard (modes.size=19 && modes.all fun m => m.nodes.size=65 && m.high.size=64 && m.high.all ok)
  let nodes := modes.flatMap (·.nodes)
  guard (nodes.size=1235 && nodes.all (fun n => n.weights.size=64 && n.coeff.size=64 &&
        n.curv.size=64 && ok n.tail && n.tail.hi≥0))
  let a (j i : Nat) := nodes[i]!.coeff[j]!
  let w (j r : Nat) := nodes[j]!.weights[r]!
  let c ← buildMap nodes.size 64 a
  let absC ← buildMap nodes.size 64 fun j i => absI (a j i)
  let curvature ← buildMap nodes.size 64 fun j i => nodes[i]!.curv[j]!
  let weights ← buildMap 64 nodes.size w
  let absW ← buildMap 64 nodes.size fun j i => absI (w j i)
  let products ← buildMap (64*24) nodes.size fun j i =>
    mul (w j (i/24)) (a (i%24) j)
  let err := orders.map fun h => add (scale aliasFactor (20*(h+14))) (rat 1 (10^13))
  guard (err.all fun e => ok e && 0≤e.lo)
  return ⟨c,absC,curvature,nodes.map (fun n => (toGrid n.tail).hi),
          weights,absW,products,modes.map (·.high),err.map (fun e => (toGrid e).hi)⟩

structure InputBox where
  center : Array Int
  radii : Array Int
  top : Array Int
  tail : Int
  q : Int
  dq : Int
  inverse : I

/-- Lower first-moment sum and upper warning-moment sum through the
first j dense orders. The warning sum starts at order two. -/
def orbitPrefix (box : Box) (m : Nat) : Nat → Option (I × I)
  | 0 => some (zero,zero)
  | j+1 => do
    let (low,powers) ← orbitPrefix box m j
    let x := interpolated box segments[j]!
    guard (ok x && 0≤x.lo)
    return (add low (lowerPt x), if j>0 then add powers (powI (upperPt x) m) else powers)

def inputBox (box : Box) (d : Domain) : Option InputBox := do
  guard (box.size=64 && box.all (fun b => ok b && 0≤b.lo && b.hi≤unit))
  let m := d.k-1
  let capI := inverseCap d.k
  let (low,powSum) ← orbitPrefix box m 256
  let unused := sub (sub capI one) low
  let tail := overNat (mul (powI (upperPt box.back!) (m-1)) unused) 2
  guard (ok tail && 0≤tail.hi)
  let rate := scale (endpoints d.left d.right) d.k
  let lambda := overNat (upperPt rate) 2
  let invF := expNeg (neg (mul lambda (add powSum (upperPt tail))))
  let f := recipPos invF
  let inv := sub (add one f) (expNeg (neg (mul lambda (powI (upperPt box[0]!) m))))
  guard (below f (whole 5) && below inv capI)
  let powers := box.map (powI · m)
  guard (powers.all ok)
  let sq := powers.map toGrid
  let q := toGrid rate
  return ⟨sq.map grMid,sq.map grRadius,sq.map (·.hi),(toGrid tail).hi,grMid q,grRadius q,inv⟩

structure DampingInput where
  center : Int
  linear : Int
  density : Int
  error : Int
  top : Int
  deriving Inhabited

/-- Taylor in the shared input powers and in density. The rounding error from
    replacing exp(base) by the point p is paid on the entire factor 1+w. -/
def orbitDamping (x : Grid) (head other q dq : Int) : DampingInput := Id.run do
  let mag := head+other
  let b := grTimesNonneg x q
  let radius := upProduct q mag + upProduct dq (min (2*gridOne) (grAbs x+mag))
  let total := gridDamp ⟨b.lo-radius,b.hi+radius⟩
  let value := gridDamp b
  let p := grMid value
  if b.hi≤0 && radius*5<2*gridOne then
    let mixed := upProduct q other + upProduct dq mag
    let rem := ceilShift (upProduct total.hi (upProduct radius radius)) 1
    let den := grTimesNonneg x p
    let err := upProduct (grRadius value) (gridOne+radius) + rem +
      upProduct p mixed + upProduct dq (grRadius den)
    return ⟨p,p,grMid den,err,total.hi⟩
  return ⟨p,0,0,max (p-total.lo) (total.hi-p),total.hi⟩

def dampingArray (ms : OrbitMatrices) (v : InputBox) (x curve head rest : Array Grid) :=
  Array.ofFn fun i : Fin x.size =>
    let other := max 0 (curve[i.val]!.hi+rest[i.val]!.hi+upProduct ms.tail[i.val]! v.tail)
    orbitDamping x[i.val]! (max 0 head[i.val]!.hi) other v.q v.dq

def headError (jac : Array Grid) (v : InputBox) (r : Nat) : Nat → Int
  | 0 => 0
  | s+1 => headError jac v r s+upProduct (grAbs jac[r*24+s]!) v.radii[s]!

def highError (ms : OrbitMatrices) (damp : Array DampingInput) (r : Nat) : Nat → Grid
  | 0 => ⟨0,0⟩
  | n+1 =>
    let s := highError ms damp r n
    let high := toGrid ms.high[n]![r]!
    let top := damp[n*65]!.top
    ⟨s.lo+downProduct (min 0 high.lo) top,s.hi+upProduct (max 0 high.hi) top⟩

def coordinateError (ms : OrbitMatrices) (v : InputBox) (damp : Array DampingInput)
    (density errors jac : Array Grid) (r : Nat) :=
  errors[r]!.hi+upProduct v.q (headError jac v r 24)+upProduct v.dq (grAbs density[r]!)+
    ceilShift damp[18*65]!.top 7+ms.remainder[r]!

def coordinateResult (ms : OrbitMatrices) (damp : Array DampingInput) (y : Array Grid) (r : Nat) (e : Int) :=
  let high := highError ms damp r 19
  toFine ⟨max 0 (gridOne/2+y[r]!.lo-e+high.lo),min gridOne (gridOne/2+y[r]!.hi+e+high.hi)⟩

def orbitImage (ms : OrbitMatrices) (d : Domain) (box : Box) : Option (Box × I) := do
  let v ← inputBox box d
  let x ← mapPoints ms.coeff v.center
  let curve ← mapPoints ms.curvature v.top
  let head ← mapPoints ms.absCoeff (v.radii.mapIdx (fun i b => if i<24 then b else 0))
  let rest ← mapPoints ms.absCoeff (v.radii.mapIdx (fun i b => if i<24 then 0 else b))
  let damping := dampingArray ms v x curve head rest
  let y ← mapPoints ms.weights (damping.map (·.center))
  let density ← mapPoints ms.weights (damping.map (·.density))
  let errors ← mapPoints ms.absWeights (damping.map (·.error))
  let jac ← mapPoints ms.products (damping.map (·.linear))
  let es := Array.ofFn fun r : Fin 64 => coordinateError ms v damping density errors jac r.val
  guard (es.all fun e => 0≤e)
  let result := Array.ofFn fun r : Fin 64 => coordinateResult ms damping y r.val es[r.val]!
  guard (result.all ok)
  return (result,v.inverse)

def membershipSlack (outer inner : Box) : I := Id.run do
  let mut s := unit
  for i in [:outer.size] do
    if inner[i]!.lo>0 then s := min s (outer[i]!.lo-inner[i]!.lo)
    s := min s (inner[i]!.hi-outer[i]!.hi)
  return ⟨s,s⟩

structure OrbitResult where
  k : Nat
  panel : Nat
  entry : Nat
  entrySlack : I
  imageSlack : I
  inverse : I
  deriving Inhabited

def panelOrbit (ms : OrbitMatrices) (d : Domain) : Option OrbitResult := do
  let (image,inv) ← orbitImage ms d d.box
  let s := membershipSlack image d.inner
  let minImage := rat (if d.k=3 then 6 else 19) (10^7)
  guard (below minImage s)
  let mut orbit := orders.map fun h => rat 1 (2^h)
  let mut inverse := inv
  for _ in [:d.entry] do
    let (next,iv) ← orbitImage ms d orbit
    orbit := next
    inverse := maxI inverse iv
  let e := membershipSlack orbit d.inner
  guard (below (rat 1 (10^8)) e && below inverse (inverseCap d.k))
  return ⟨d.k,d.index,d.entry,e,s,inverse⟩

def orbitGroup (k start count : Nat) : Option (Array OrbitResult) := do
  let ds ← panelFamily k
  guard (count>0 && start+count≤ds.size)
  let ms ← orbitMatrices
  let mut out := #[]
  for i in [start:start+count] do out := out.push (← panelOrbit ms ds[i]!)
  return out

end SPA.Global
