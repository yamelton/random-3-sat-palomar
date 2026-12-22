module
public import EndpointAudit.Inputs
import all EndpointAudit.Inputs
@[expose] public section


namespace SPA

def factorial (n : Nat) := (List.range n).foldl (fun total j => total * (j + 1)) 1

def choose (n k : Nat) :=
  if k > n then 0 else factorial n / (factorial k * factorial (n-k))

abbrev Law := List (I × I)
def atoms (r : Trial) : Law :=
  r.atoms.map fun (x,w) => (rat x r.xden,rat w r.wden)

-- Group iid products by multiplicities. The successive binomial coefficients
-- give the multinomial weight, including repeated sites.
def products : Law → Nat → Law
  | [], d => if d = 0 then [(one,one)] else []
  | (x,w)::rest, d => (List.range (d+1)).flatMap fun i =>
      let p := powI x i
      let a := scale (powI w i) (choose d i)
      (products rest (d-i)).map fun (u,v) => (mul p u,mul a v)

def expectation (law : Law) (f : I → I) : I :=
  law.foldl (fun acc (r,w) => add acc (mul w (f r))) zero

def logCost (p : I) := neg (logBelowOne (sub one p))

def moment (law : Law) (h : Nat) := expectation law (powI · h)

def fieldCap (law : Law) (rate : I) :=
  mul rate (expectation law fun p => divPos (mul p p) (sub one p))

def qBound (k : Nat) : I := Id.run do
  if k = 3 then return rat 98 100
  if k ≤ 5 then return rat 99 100
  let p := rat 1 (2^k)
  let eps := mul (rat (121*k) 100) p
  let w := fun h : Nat =>
    powI (add (overNat eps 2) (overNat (sub one eps) (2^h))) (k-2)
  let z := scale p 2
  let z2 := mul z z
  let A := divPos (rat (694*k*(k-1)) 1000) (scale p 2)
  let s := mul (add (overNat z 2) z2) (w 1)
  let b := add (mul (add (rat 1 8) (overNat z 2))
                  (add (w 2) (overNat (scale (w 3) 3) 2))) (mul z2 (w 2))
  return mul A (add (w 4) (maxI s b))

/-- Each grid column initially contains w_i cos(j Y_i/16).
    The amplitude at mode n is obtained with (sqrt(1-P_i))^n. -/
structure Mark where
  weight : I
  root : I
  cosines : Array I
  deriving Inhabited

def makeMarks (law : Law) : Array Mark :=
  law.toArray.map fun (p,w) =>
    ⟨w, sqrtI (sub one p), phases (cisUnit (overNat (logCost p) 16)) 1024⟩

def decayGrid : Array I := Id.run do
  let base := expNeg (neg (overNat pi 16))
  let mut xs := #[one]
  for j in [1:1025] do
    let v := if j%2 = 0 then mul xs[j/2]! xs[j/2]! else mul xs[j-1]! base
    xs := xs.push v
  return xs

structure Fourier where
  score : I
  image : Array I
  deriving Inhabited

def fourier (r : Trial) (t : I) (R : Nat) (ms : Array Mark) (ey ey2 clause : I) : Fourier := Id.run do
  let rate := overNat (scale t r.k) 2
  let mut site := sub (mul rate ey) ln2
  let mut output := Array.replicate R (rat 1 2)
  let mut psiLast := invalid
  let mut amplitudes := ms.map (·.weight)
  let mut g0 := #[zero]
  let mut g1 := #[whole 2]
  for j in [1:1025] do
    let u := decayGrid[j]!
    let u2 := mul u u
    let freq := rat j 16
    g0 := g0.push (divPos (scale u 4) (mul freq (sub one u2)))
    g1 := g1.push (divPos (scale u 4) (add one u2))
  for n in [:25] do
    let g := if n%2 = 0 then g0 else g1
    let mut sums := Array.replicate 1025 zero
    for i in [:ms.size] do
      let cosines := ms[i]!.cosines
      let mass := amplitudes[i]!
      for j in [:1025] do
        sums := sums.modify j (add · (mul mass cosines[j]!))
    let mut nextG := Array.replicate 1025 zero
    for j in [:1025] do
      let freq := rat j 16
      let exponent := scale (mul rate (sub sums[j]! one)) 2
      -- The real transform of (1-P)^(n/2+i t) is at most one.
      let psi := expNeg (cap exponent exponent.lo 0)
      if j = 0 && n = 24 then psiLast := psi
      let wden := if j = 0 then 64 else 32
      if n = 0 && j = 0 then
        site := sub site (overNat (divPos (scale (mul rate ey2) 2) pi) wden)
        let mut harmonic := zero
        for h in [1:R+1] do
          output := output.modify (h-1) (fun v => sub v (overNat (divPos (scale harmonic 2) pi) wden))
          harmonic := add harmonic (rat 1 h)
        nextG := nextG.set! j (recipPos pi)
      else
        let weight := overNat (mul g[j]! psi) wden
        let sw := if n = 0 then overNat (mul g[j]! (sub psi one)) wden else weight
        site := add site sw
        let mut a : PairI := ⟨one,zero⟩
        for h in [1:R+1] do
          let factor : PairI := ⟨sub (whole (h-1)) (rat n 2),neg freq⟩
          let raw := times a factor
          a := ⟨overNat raw.re h,overNat raw.im h⟩
          output := output.modify (h-1) (add · (scale (mul weight a.re) h))
        let factor := rat (64*n*n+j*j) (256*(n+1)*(n+2))
        nextG := nextG.set! j (mul g[j]! factor)
    if n%2 = 0 then g0 := nextG else g1 := nextG
    amplitudes := amplitudes.mapIdx fun i v => mul v ms[i]!.root
  let smode := overNat psiLast ((2^24)*25)
  let mmode := overNat (scale psiLast 4) (2^12)
  -- The fixed positive errors cover frequency truncation and mesh aliases
  -- for R <= 256 and E cosh(Z) < 5 (checked in gridErrors and evaluate).
  let serr := add smode (rat 1 (10^18))
  let merr := add mmode (rat 1 (10^15))
  let score := sub site (mul (scale t (r.k-1)) clause)
  let sym := fun (e : I) => if ok e && e.lo >= 0 then (⟨-e.hi,e.hi⟩ : I) else invalid
  return ⟨add score (sym serr), output.map (fun m => add m (sym merr))⟩

-- These are the high-frequency and periodization majorants in Appendix A.
def gridErrors : Bool := Id.run do
  let d := expNeg (neg (scale pi 16))
  let inverse := divPos d (sub one d)
  let aliasS := scale inverse 50
  let aliasM := scale inverse (4*(256/2+7)*5)
  let a := rat (9*25*96^24) (64*factorial 24)
  let hfS := mul a (expNeg (neg (scale pi 64)))
  let hfM := mul (scale a 256) (expNeg (neg (scale pi 32)))
  return below (add aliasS hfS) (rat 1 (10^18)) &&
         below (add aliasM hfM) (rat 1 (10^15)) &&
         aboveCutoff
where
  -- N = 24, T = 64 and step = 1/16.
  aboveCutoff := (2*(4*64^2+24^2)*4 <= 9*(4*64^2)) &&
                 below (rat 23 64) (sub (overNat pi 2) (rat 1 2))

def gain (r : Trial) (t : I) (y : Array I) : I := Id.run do
  let law := atoms r
  let p := rat 1 (2^r.k)
  let eps := mul (rat (121*r.k) 100) p
  let R := y.size
  if R = 0 then return invalid
  let mut residual := zero
  for h in [1:R+1] do
    let xh := moment law h
    let diff := absI (sub y[h-1]! xh)
    let caph := if r.k = 4 then (if h ≤ 2 then one else rat 2 h)
                else add (overNat eps 2) (overNat (sub one eps) (2^h))
    residual := add residual (overNat (mul (powI caph (r.k-2)) (mul diff diff)) h)
  let tailCap := if r.k = 4 then whole 2 else rat 7 8
  let v := maxI (cap y[R-1]! 0 unit) (moment law (R+1))
  let tailErr := overNat (mul (mul v v) (powI (overNat tailCap R) (r.k-2))) (r.k-2)
  residual := add residual tailErr
  return divPos (mul (scale t (choose r.k 2)) residual) (sub one (qBound r.k))

def commonMembership (r : Trial) : Bool := Id.run do
  if r.k < 5 then return true  -- the small-k branches use their own tests.
  let law := atoms r
  let p := rat 1 (2^r.k)
  let eps := mul (rat (121*r.k) 100) p
  let mu := overNat (sub one p) 2
  if !atMost mu (moment law 1) then return false
  for h in [1:201] do
    let xh := moment law h
    let b := add (overNat eps 2) (overNat (sub one eps) (2^h))
    if !atMost xh b then return false
    if atMost xh (overNat eps 2) then return true
  return false

structure Result where
  inputOK : Bool
  leftMargin : I
  rightMargin : I
  strictTrialOK : Bool
  smallExampleOK : Bool
  deriving Inhabited

/-- The trial tests for rows 4 through 10. Row 3 uses its own residual and score checks. -/
def evaluate (r : Trial) : Result := Id.run do
  if r.k < 4 then return ⟨false,invalid,invalid,false,false⟩
  let law := atoms r
  let warningLaw := products law (r.k-1)
  let ey := expectation warningLaw logCost
  let ey2 := expectation warningLaw (fun u => powI (logCost u) 2)
  let clause := expectation (products law r.k) logCost
  let ms := makeMarks warningLaw
  let inverse := expectation law fun u => recipPos (sub one u)
  let capI := if r.k = 4 then whole 5 else rat 11 4
  let largest := if r.k ≤ 4 then r.right else r.t
  let hasMass := r.wden > 0 && r.xden > 0 && r.atoms.all (fun (x,w) => x < r.xden && w > 0) &&
    (r.atoms.map (·.2)).sum = r.wden
  let hLow := sub (scale ln2 (2^r.k)) (whole 2)
  let hHigh := scale ln2 (2^r.k)
  let onInterval := below hLow r.left && r.left10 < r.right10 && r.left10 ≤ r.t10 &&
                    r.t10 ≤ r.right10 && below r.right hHigh
  let fieldOK := atMost (fieldCap warningLaw (overNat (scale largest r.k) 2)) (rat 8 5)
  let numOK := gridErrors && above && hasMass && fieldOK && below inverse capI &&
    onInterval && commonMembership r && below (qBound r.k) one
  if r.k = 4 then
    let left := fourier r r.left 256 ms ey ey2 clause
    let right := fourier r r.right 0 ms ey ey2 clause
    let error := gain r r.left left.image
    return ⟨numOK, neg (add left.score error),right.score,pos right.score,true⟩
  else
    let ft := fourier r r.t 64 ms ey ey2 clause
    let e := gain r r.t ft.image
    let sl := powI (overNat (sub one (rat 1 (2^r.k))) 2) r.k
    let lMargin := sub (mul sl (sub r.t r.left)) (add ft.score e)
    let rMargin := add (mul sl (sub r.right r.t)) ft.score
    let extra := r.k != 5 || (below (rat 415 (10^10)) ft.score &&
         below (add ft.score e) (rat 443 (10^9)) &&
         below (rat 826 (10^9)) (mul sl (sub r.t r.left)))
    return ⟨numOK,lMargin,rMargin,r.k > 6 || pos ft.score,extra⟩
where
  -- exp(8/5) < 5, as needed for the alias estimate.
  above := below (rat 1 5) (expNeg (rat (-8) 5))

def Result.passed (a : Result) : Bool :=
  a.inputOK && pos a.leftMargin && pos a.rightMargin && a.strictTrialOK && a.smallExampleOK

end SPA
