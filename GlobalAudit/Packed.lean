module
public import EndpointAudit.Interval
import all EndpointAudit.Interval
public section


namespace SPA.Global

/-- Integer endpoints on the 2^-60 grid. Transcendental tables and coefficient
    enclosures are constructed on the finer grid of EndpointAudit.Interval. -/
structure Grid where
  lo : Int
  hi : Int
  deriving Inhabited, Repr

def gridBits : Nat := 60
def gridOne : Int := 2^gridBits
def floorShift (x : Int) (b : Nat) := x >>> b
def ceilShift (x : Int) (b : Nat) := -((-x) >>> b)
def toGrid (v : I) : Grid :=
  if ok v then ⟨floorShift v.lo (bits-gridBits),ceilShift v.hi (bits-gridBits)⟩ else ⟨1,0⟩
def toFine (v : Grid) : I := ⟨v.lo <<< (bits-gridBits),v.hi <<< (bits-gridBits)⟩
def grPoint (x : Int) : Grid := ⟨x,x⟩
def grMid (a : Grid) := floorShift (a.lo+a.hi) 1
def grRadius (a : Grid) := a.hi-grMid a
def grAbs (a : Grid) := max (-a.lo) a.hi
def upProduct (a b : Int) := ceilShift (a*b) gridBits
def downProduct (a b : Int) := floorShift (a*b) gridBits
def grTimesNonneg (a : Grid) (b : Int) : Grid := ⟨downProduct a.lo b, upProduct a.hi b⟩

/-- Each lane holds a nonnegative coordinate. Split and join balanced halves
    to avoid repeatedly shifting a full-length integer for single coordinates. -/
def laneBits : Nat := 192
def laneBase : Nat := 2^laneBits

def packAux (a : Array Int) (bias : Int) (start len : Nat) (fuel : Nat) : Nat :=
  match fuel with
  | 0 => Id.run do
    let mut out := 0
    for j in [:len] do out := (out <<< laneBits) + (a[start+len-1-j]!-bias).toNat
    return out
  | f+1 =>
    let n := len/2
    packAux a bias start n f + (packAux a bias (start+n) (len-n) f <<< (laneBits*n))

/-- One signed coordinate in a pair of radix-2^192 accumulators. -/
def readLane (p n : Nat) (bias : Int) (i : Nat) : Int :=
  Int.ofNat ((p >>> (laneBits*i)) &&& (laneBase-1)) -
  Int.ofNat ((n >>> (laneBits*i)) &&& (laneBase-1)) + bias

def unpackDigits (p n : Nat) (bias : Int) (len : Nat) (acc : Array Int) (fuel : Nat) : Array Int :=
  match fuel with
  | 0 => acc ++ Array.ofFn (fun i : Fin len => readLane p n bias i)
  | f+1 =>
    let left := len/2
    let b := left*laneBits
    let mask := (1 <<< b)-1
    let a := unpackDigits (p &&& mask) (n &&& mask) bias left acc f
    unpackDigits (p >>> b) (n >>> b) bias (len-left) a f

/-- A column contains grid centers shifted by its minimum. coeffError bounds
    the distance of *every* original real coefficient from its grid center,
    in grid units. rangeSum is the sum of the column ranges. -/
structure PackedMap where
  rows : Nat
  packed : Array Nat
  shifts : Array Int
  rangeSum : Nat
  coeffError : Int
  deriving Inhabited

set_option backward.do.legacy true in
def buildMap (rows cols : Nat) (coefficient : Nat → Nat → I) : Option PackedMap := Id.run do
  if rows == 0 || cols == 0 then return none
  let mut packed := Array.mkEmpty cols
  let mut shifts := Array.mkEmpty cols
  let mut ranges := 0
  let mut err : Int := 0
  for j in [:cols] do
    let mut a := Array.mkEmpty rows
    let mut bottom : Int := 0
    let mut top : Int := 0
    for i in [:rows] do
      let v := coefficient j i
      if !ok v then return none
      let g := toGrid v
      let c := grMid g
      a := a.push c
      bottom := min bottom c
      top := max top c
      err := max err (grRadius g)
    packed := packed.push (packAux a bottom 0 rows (rows.log2-3))
    shifts := shifts.push bottom
    ranges := ranges+(top-bottom).toNat
  return some ⟨rows,packed,shifts,ranges,err⟩

structure PackedSums where
  positive : Nat := 0
  negative : Nat := 0
  bias : Int := 0
  total : Nat := 0
  biggest : Nat := 0

/-- Accumulate the first j columns, maintaining the two signed sums. -/
def packedSums (m : PackedMap) (x : Array Int) : Nat → PackedSums
  | 0 => {}
  | j+1 =>
    let st := packedSums m x j
    let v := x[j]!
    let a := v.natAbs
    { positive := if v>0 then st.positive+m.packed[j]!*a else st.positive
      negative := if v<0 then st.negative+m.packed[j]!*a else st.negative
      bias := st.bias+v*m.shifts[j]!
      total := st.total+a
      biggest := max st.biggest a }

/-- The scalar multipliers are signed integers in grid units. The positive
    and negative packed sums are separate. The guard bounds every lane of
    both sums strictly below its base, so no inter-coordinate carry occurs.
    Matrix entry uncertainty costs at most coeffError * sum |x_j| before
    the final outward shift. No machine-word wraparound is used. -/
def mapPoints (m : PackedMap) (x : Array Int) : Option (Array Grid) := Id.run do
  if x.size != m.packed.size then return none
  let st := packedSums m x x.size
  if st.biggest*m.rangeSum >= laneBase then return none
  let err := m.coeffError*st.total
  let raw := unpackDigits st.positive st.negative st.bias m.rows (Array.mkEmpty m.rows) (m.rows.log2-3)
  return some (raw.map fun v => ⟨floorShift (v-err) gridBits,ceilShift (v+err) gridBits⟩)

/-- Tables for exp(-j/256^t), with t=0,...,4. All entries are derived
    from the rational Taylor/interval computation, including j=0. -/
def expTables : Array (Array Grid) := Id.run do
  let mut tables := #[]
  for t in [:5] do
    let factor := expNeg (rat (-1) (256^t))
    let mut v := one
    let mut row := #[]
    for _ in [:256] do
      row := row.push (toGrid v)
      v := mul v factor
    tables := tables.push row
  return tables

def gridExpPoint (x : Int) : Grid := Id.run do
  let a := (-min x 0).toNat
  if a ≥ 64*gridOne.toNat then return ⟨0,1⟩
  let mut lo := gridOne
  let mut hi := gridOne
  for t in [:5] do
    let j := (a >>> (gridBits-8*t)) &&& 255
    let f := expTables[t]![j]!
    lo := downProduct lo f.lo
    hi := upProduct hi f.hi
  let rem : Int := a &&& ((1 <<< (gridBits-32))-1)
  -- 1-r <= exp(-r) <= 1-r+r²/2; here r<2^-32, so r²/2<2^-60.
  return ⟨max 0 (downProduct lo (gridOne-rem)),min gridOne (upProduct hi (gridOne-rem+1))⟩

def gridExpValid : Bool :=
  gridBits=60 && bits≥gridBits && 2*32+1>gridBits &&
  below (expNeg (whole (-64))) (rat 1 (2^gridBits)) &&
  expTables.all (fun t => t.size=256 && t.all (fun g => 0≤g.lo && g.lo≤g.hi && g.hi≤gridOne+1))

def gridDamp (v : Grid) : Grid := ⟨(gridExpPoint v.lo).lo,(gridExpPoint v.hi).hi⟩

end SPA.Global
