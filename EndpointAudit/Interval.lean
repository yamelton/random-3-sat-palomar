module
public import Std
@[expose] public section
set_option backward.do.legacy true


namespace SPA

/-- Endpoints are integers in units of 2^-384. An inverted interval propagates failure. -/
structure I where
  lo : Int
  hi : Int
  deriving Inhabited, Repr

def bits : Nat := 384
def unit : Int := 2 ^ bits
def invalid : I := ⟨1, 0⟩
def ok (a : I) : Bool := a.lo <= a.hi
def ceilDiv (a b : Int) : Int := -((-a) / b)
def rat (a b : Int) : I :=
  if b > 0 then ⟨a*unit / b, ceilDiv (a*unit) b⟩ else invalid
def whole (a : Int) : I := ⟨a*unit, a*unit⟩
def zero := whole 0
def one := whole 1

def add (a b : I) : I :=
  if ok a && ok b then ⟨a.lo+b.lo, a.hi+b.hi⟩ else invalid
def neg (a : I) : I := ⟨-a.hi,-a.lo⟩
def sub (a b : I) := add a (neg b)
def scale (a : I) (n : Nat) : I :=
  if ok a then ⟨a.lo*n,a.hi*n⟩ else invalid
def overNat (a : I) (n : Nat) : I :=
  if ok a && n > 0 then ⟨a.lo/(n:Int),ceilDiv a.hi n⟩ else invalid
def mul (a b : I) : I :=
  if !(ok a && ok b) then invalid else
  let (l,h) := if a.lo >= 0 then
    if b.lo >= 0 then (a.lo*b.lo,a.hi*b.hi)
    else if b.hi <= 0 then (a.hi*b.lo,a.lo*b.hi)
    else (a.hi*b.lo,a.hi*b.hi)
  else if a.hi <= 0 then
    if b.lo >= 0 then (a.lo*b.hi,a.hi*b.lo)
    else if b.hi <= 0 then (a.hi*b.hi,a.lo*b.lo)
    else (a.lo*b.hi,a.lo*b.lo)
  else if b.lo >= 0 then (a.lo*b.hi,a.hi*b.hi)
  else if b.hi <= 0 then (a.hi*b.lo,a.lo*b.lo)
  else (min (a.lo*b.hi) (a.hi*b.lo), max (a.lo*b.lo) (a.hi*b.hi))
  ⟨l/unit,ceilDiv h unit⟩
def recipPos (a : I) : I :=
  if ok a && a.lo > 0 then ⟨unit^2 / a.hi, ceilDiv (unit^2) a.lo⟩ else invalid
def divPos (a b : I) := mul a (recipPos b)
def absI (a : I) : I :=
  if !ok a then invalid else
  if a.lo >= 0 then a else if a.hi <= 0 then neg a else ⟨0,max (-a.lo) a.hi⟩
def maxI (a b : I) : I :=
  if ok a && ok b then ⟨max a.lo b.lo,max a.hi b.hi⟩ else invalid
def cap (a : I) (l h : Int) : I :=
  if ok a then ⟨max l a.lo,min h a.hi⟩ else invalid
def widenUnits (a : I) (n : Nat) : I :=
  if ok a then ⟨a.lo-n,a.hi+n⟩ else invalid
def powI (a : I) (n : Nat) : I := Id.run do
  let mut y := one
  let mut x := a
  let mut n := n
  for _ in [:n.log2+1] do
    if n % 2 = 1 then y := mul y x
    x := mul x x
    n := n/2
  return y
def floorSqrt (n : Nat) : Nat := Id.run do
  let mut left := 0
  let mut right := 2 ^ (n.log2/2+1)
  for _ in [:n.log2+3] do
    if right-left <= 1 then break
    let mid := (left+right)/2
    if mid*mid <= n then left := mid else right := mid
  return left

def sqrtI (a : I) : I :=
  if ok a && a.lo >= 0 then
    let l : Int := floorSqrt (a.lo*unit).toNat
    let h : Int := floorSqrt (a.hi*unit).toNat+1
    if l^2 <= a.lo*unit && a.hi*unit <= h^2 then ⟨l,h⟩ else invalid
  else invalid

/-- Machin's identity with the alternating arctangent series. -/
def atanInv (n : Nat) : I := Id.run do
  if n < 5 then return invalid
  let x := rat 1 n
  let x2 := neg (mul x x)
  let mut p := x
  let mut s := zero
  for i in [:96] do
    s := add s (overNat p (2*i+1))
    p := mul p x2
  -- (1/5)^193/193 < 2^-384.
  return widenUnits s 1
def pi := sub (scale (atanInv 5) 16) (scale (atanInv 239) 4)

/-- 2 atanh((z-1)/(z+1)), with |(z-1)/(z+1)| <= 1/2. -/
def logUnit (z : I) : I := Id.run do
  let u := divPos (sub z one) (add z one)
  if !ok u || (absI u).hi > unit/2 then return invalid
  let u2 := mul u u
  let mut p := u
  let mut s := zero
  for i in [:200] do
    s := add s (overNat p (2*i+1))
    p := mul p u2
  -- 2 (1/2)^401 / (401(1-1/4)) < one unit.
  return widenUnits (scale s 2) 1
def ln2 := logUnit (whole 2)
def logBelowOne (a : I) : I := Id.run do
  if !ok a || a.lo <= 0 || a.hi > unit then return invalid
  let mut z := a
  let mut shifts := 0
  for _ in [:bits+1] do
    if z.lo >= unit then break
    z := scale z 2
    shifts := shifts+1
  return sub (logUnit z) (scale ln2 shifts)

/-- exp(x) for x<=0. Reduce the nonnegative exponent to at most 1/32,
    sum its positive Taylor series, take a reciprocal, then square back. -/
def expNeg (a : I) : I := Id.run do
  if !ok a || a.hi > 0 then return invalid
  if a.hi <= -(bits:Int)*unit then return ⟨0,1⟩
  let clipped := a.lo < -(bits:Int)*unit
  let mut v : I := ⟨-a.hi, min (-a.lo) ((bits:Int)*unit)⟩
  let mut shifts := 0
  for _ in [:20] do
    if v.hi <= unit/32 then break
    v := overNat v 2
    shifts := shifts+1
  if v.hi > unit/32 then return invalid
  let mut term := one
  let mut s := one
  for i in [1:57] do
    term := overNat (mul term v) i
    s := add s term
  -- exp(1/32) (1/32)^57 / 57! < 2^-384.
  s := recipPos (add s ⟨0,1⟩)
  for _ in [:shifts] do s := mul s s
  if !ok s then return invalid
  if clipped then return ⟨0,s.hi⟩
  return s

structure PairI where
  re : I
  im : I
  deriving Inhabited
def times (a b : PairI) : PairI :=
  ⟨sub (mul a.re b.re) (mul a.im b.im), add (mul a.re b.im) (mul a.im b.re)⟩

/-- sine and cosine on [-1,1]. The first omitted term in either series
    has magnitude at most 1/101! < 2^-384. -/
def cisUnit (a : I) : PairI := Id.run do
  if !ok a || (absI a).hi > unit then return ⟨invalid,invalid⟩
  let u := neg (mul a a)
  let mut c := one
  let mut s := a
  let mut cv := one
  let mut sv := a
  for i in [1:51] do
    cv := overNat (mul cv u) ((2*i-1)*(2*i))
    sv := overNat (mul sv u) ((2*i)*(2*i+1))
    c := add c cv
    s := add s sv
  return ⟨widenUnits c 1,widenUnits s 1⟩

def phases (base : PairI) (n : Nat) : Array I := Id.run do
  let mut a : Array PairI := #[⟨one,zero⟩]
  for j in [1:n+1] do
    let z := if j % 2 = 0 then times a[j/2]! a[j/2]! else times a[j-1]! base
    a := a.push ⟨cap z.re (-unit) unit,cap z.im (-unit) unit⟩
  return a.map (·.re)

def pos (a : I) := ok a && a.lo > 0
def below (a b : I) := ok a && ok b && a.hi < b.lo
def atMost (a b : I) := ok a && ok b && a.hi <= b.lo

end SPA
