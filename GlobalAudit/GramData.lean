module
public import GlobalAudit.Panels
import all GlobalAudit.Panels
public import GlobalAudit.Scalars
import all GlobalAudit.Scalars
@[expose] public section
set_option backward.do.legacy true


namespace SPA.Global
open ThreeBox

def headSize : Nat := 256
def mesh : Nat := 64
def maxDim : Nat := 17

structure MomentBounds where
  first : Nat
  last : Nat
  left : I
  right : I
  lower : Box
  upper : Box
  tail : I
  cap : I
  deriving Inhabited

def boundsGroup (ds : Array Domain) (start count : Nat) : Option MomentBounds := do
  guard (count>0 && start+count≤ds.size)
  let d := ds[start]!
  let M := inverseCap d.k
  let mut hull := d.box
  for i in [start+1:start+count] do
    let b := ds[i]!.box
    hull := hull.mapIdx fun j v => ⟨min v.lo b[j]!.lo,max v.hi b[j]!.hi⟩
  let mut low := #[]
  let mut high := #[]
  let mut total := zero
  for h in [1:headSize+1] do
    let v := interpolated hull segments[h-1]!
    let u := minI (upperPt v) (if h=1 then rat 1 2 else overNat (sub M one) (2*h))
    guard (ok v && ok u && 0≤v.lo && v.lo≤u.hi)
    low := low.push (lowerPt v)
    high := high.push (upperPt u)
    total := add total (lowerPt v)
  let tail := overNat (mul (powI high.back! (d.k-2)) (sub (sub M one) total)) 2
  guard (ok tail && 0≤tail.lo)
  return ⟨start+1,start+count,d.left,ds[start+count-1]!.right,low,high,upperPt tail,M⟩

def boundsFive : MomentBounds :=
  let hs := (List.range headSize).toArray.map (·+1)
  ⟨1,1,rat 2018 100,rat 2219 100,hs.map (fun h => lowerPt (powI (lowMean 5) h)),
    hs.map (fun h => upperPt (commonCap 5 h)),rat (7^4) (8^4*3*headSize^3),rat 11 4⟩

structure CoeffNode where
  reUpper : Array Int
  tailMod : Int
  deriving Inhabited

/-- Re a_h at the exact mesh point n/2+i*j/64, followed by |a_256|. -/
def coefficientNode (n j : Nat) : Option CoeffNode := do
  let mut a : PairI := ⟨one,zero⟩
  let mut reUpper := Array.mkEmpty headSize
  for h in [:headSize] do
    let b := (mesh*h : Int) - (mesh/2)*n
    let den := mesh*(h+1)
    a := ⟨overNat (add (signedScale a.re b) (scale a.im j)) den,
          overNat (sub (signedScale a.im b) (scale a.re j)) den⟩
    guard (ok a.re && ok a.im)
    reUpper := reUpper.push a.re.hi
  let norm := sqrtI (add (powI (absI a.re) 2) (powI (absI a.im) 2))
  guard (ok norm)
  return ⟨reUpper,norm.hi⟩

/-- The real and imaginary coefficient numerators, ordered by increasing
power of the frequency. A carry is the preceding coefficient's linear term. -/
def featureStep (b : Int) (carry : Int × Int) : List (Int × Int) → List (Int × Int)
  | [] => [carry]
  | (r,i)::p => (b*r+carry.1,b*i+carry.2)::featureStep b (2*i,-2*r) p

def featureInts (n : Nat) : Nat → List (Int × Int)
  | 0 => [(1,0)]
  | h+1 => featureStep ((2:Int)*h-n) (0,0) (featureInts n h)

def featureDen : Nat → Nat
  | 0 => 1
  | h+1 => featureDen h*(2*(h+1))

def rowInts (n h : Nat) : List Int :=
  let p := (featureInts n h).map Prod.fst
  if n=0 then p.tail else p

def features (n dim : Nat) : Array ThreeBox.Box :=
  Array.ofFn (fun j : Fin dim => ((rowInts n (j.val+1)).map
    (fun a => rat a (featureDen (j.val+1)))).toArray)

/-- Tabulate the first `width` entries E_{r,j}. At order j+1 the
two extra entries in the previous row suffice for every recurrence. -/
def momentRow : (j width : Nat) → Vector Int width
  | 0, width => Vector.replicate width 1
  | j+1, width =>
    let e := momentRow j (width+2)
    Vector.ofFn fun r =>
      (r.val*(r.val+1) : Nat)*e.get ⟨r.val+2, by omega⟩ -
        (r.val*r.val : Nat)*e.get ⟨r.val, by omega⟩

def evenMoments (n dim : Nat) : Box :=
  let m := if n=0 then 2 else n
  let coeff : Int := if n=0 then 4 else 2
  Array.ofFn fun j : Fin (dim+1) =>
    rat (coeff*(momentRow j.val (m+1)).get ⟨m, Nat.lt_succ_self m⟩) (m*2^(m+2*j.val))

def gramCell (moments : Box) (i j : Nat) (p q : I) : I :=
  if (p.lo=0 && p.hi=0) || (q.lo=0 && q.hi=0) then zero
  else if (i+j)%2=0 then mul (mul p q) (moments.getD ((i+j)/2) invalid)
  else invalid

def gramFold (term : Nat → I → I) : Nat → List I → I
  | _, [] => zero
  | i, a::as => add (term i a) (gramFold term (i+1) as)

def gramEntry (p q moments : Box) : I :=
  gramFold (fun i a => gramFold (fun j b => gramCell moments i j a b) 0 q.toList) 0 p.toList

def primitive (coeff : Box) (t : I) : I :=
  mul t (coeff.foldr (fun c v => add c (mul t v)) zero)

def triangle (row col : Nat) := row*(row+1)/2+col

structure ModeTables where
  nodes : Array CoeffNode
  gram : Box
  averages : Array Box
  weight : Box
  deriving Inhabited

def baseMode (n : Nat) : Nat := if n=0 then 0 else if n%2=1 then 1 else 2

def baseWeightBox (base : Nat) (t u : I) : I :=
  let u2 := mul u u
  if base=1 then divPos (scale u 4) (add one u2)
  else divPos (scale (mul t u) (if base=0 then 4 else 2)) (sub one u2)

def cellWeightBox (n : Nat) (t left u : I) : I := Id.run do
  let base := baseMode n
  let mut w := baseWeightBox base t u
  for i in [:(n-base)/2] do
    let b := base+2*i
    w := mul w (overNat (add (rat (b*b) 4) (mul left left)) ((b+1)*(b+2)))
  return w

def tabulateM {α : Type} (length : Nat) (f : Nat → Option α) : Option (Array α) := do
  let mut xs := Array.mkEmpty length
  for i in [:length] do xs := xs.push (← f i)
  return xs

def triangleTable {α : Type} (f : Nat → Nat → α) : Nat → Array α
  | 0 => #[]
  | d+1 => triangleTable f d ++ Array.ofFn (fun c : Fin (d+1) => f d c.val)

def decayTable (decay : I) : Nat → Box
  | 0 => #[one]
  | j+1 =>
    let prev := decayTable decay j
    prev.push (mul prev.back! decay)

def primitiveRows (integral : Array Box) (j : Nat) : Box :=
  let t := rat j mesh
  integral.map (fun p => primitive p t)

def averageRows (prev curr : Box) : Box :=
  curr.mapIdx fun i v => scale (sub v prev[i]!) mesh

def modeGram (n dim : Nat) : Box :=
  let pol := features n dim
  let moments := evenMoments n dim
  triangleTable (fun r c => gramEntry pol[r]! pol[c]! moments) dim

def modeAverages (n dim cells : Nat) : Array Box :=
  let pol := features n dim
  let integral := pol.map (fun row => row.mapIdx fun i v => overNat v (i+1))
  let primitives := Array.ofFn (fun j : Fin (cells+1) => primitiveRows integral j.val)
  Array.ofFn (fun j : Fin cells => averageRows primitives[j.val]! primitives[j.val+1]!)

def modeWeights (n cells : Nat) : Box :=
  let decay := expNeg (neg (overNat pi mesh))
  let powers := decayTable decay cells
  Array.ofFn (fun j : Fin cells =>
    cellWeightBox n (rat (j.val+1) mesh) (rat j.val mesh) powers[j.val+1]!)

def modeTables (n T dim : Nat) : Option ModeTables := do
  let cells := if n=8 then 0 else mesh*T
  guard (4*T^2+n^2≤4*(headSize*(n+2)+1))
  let nodes ← tabulateM (cells+1) (coefficientNode n)
  if n=8 then return ⟨nodes,#[],#[],#[]⟩
  let gram := modeGram n dim
  guard (gram.all ok)
  let averages := modeAverages n dim cells
  let weights := modeWeights n cells
  guard (averages.all (·.all ok) && weights.all pos)
  return ⟨nodes,gram,averages,weights.map lowerPt⟩

def fourierTables (T dim : Nat) : Option (Array ModeTables) := do
  guard (0<T && T≤12 && 0<dim && dim≤maxDim)
  tabulateM 9 (fun n => modeTables n T dim)

end SPA.Global
