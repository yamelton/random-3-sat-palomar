module
public import EndpointAudit.Verify
import all EndpointAudit.Verify
@[expose] public section


open SPA

namespace SPA.ThreeScore

/-- The 32-mode specialization of the score component of SPA.fourier, on
    the same 1/16 frequency grid through 64. It returns the retained partial
    score and the last damping factor (used to bound the omitted modes). -/
def retainedScore (t : I) (warnings : Law) (clause : I) : I × I := Id.run do
  let marks := makeMarks warnings
  let rate := overNat (scale t 3) 2
  let ey := expectation warnings logCost
  let ey2 := expectation warnings fun p => powI (logCost p) 2
  let mut site := sub (mul rate ey) ln2
  let mut last := invalid
  let mut amplitudes := marks.map (·.weight)
  let mut even := #[zero]
  let mut odd := #[whole 2]
  for j in [1:1025] do
    let u := decayGrid[j]!
    let usq := mul u u
    even := even.push (divPos (scale u 4) (mul (rat j 16) (sub one usq)))
    odd := odd.push (divPos (scale u 4) (add one usq))
  for n in [:33] do
    let g := if n % 2 == 0 then even else odd
    let mut sums := Array.replicate 1025 zero
    for i in [:marks.size] do
      let mass := amplitudes[i]!
      let cosines := marks[i]!.cosines
      for j in [:1025] do
        sums := sums.modify j (add · (mul mass cosines[j]!))
    let mut next := Array.replicate 1025 zero
    for j in [:1025] do
      let exponent := scale (mul rate (sub sums[j]! one)) 2
      let psi := expNeg (cap exponent exponent.lo 0)
      if n == 32 && j == 0 then last := psi
      let den := if j == 0 then 64 else 32
      if n == 0 && j == 0 then
        site := sub site (overNat (divPos (scale (mul rate ey2) 2) pi) den)
        next := next.set! j (recipPos pi)
      else
        let f := if n == 0 then sub psi one else psi
        site := add site (overNat (mul g[j]! f) den)
        next := next.set! j (mul g[j]! (rat (64*n*n+j*j) (256*(n+1)*(n+2))))
    if n % 2 == 0 then even := next else odd := next
    amplitudes := amplitudes.mapIdx fun i a => mul a marks[i]!.root
  return (sub site (mul (scale t 2) clause), last)

structure Certificate where
  hypotheses : Bool
  meshError : I
  frequencyError : I
  modeTail : I
  score : I
  deriving Inhabited

def scoreAt (row : Trial) (t : I) : Certificate := Id.run do
  let law := atoms row
  let warnings := products law 2
  let clause := expectation (products law 3) logCost
  let (retained, last) := retainedScore t warnings clause
  let d := expNeg (neg (scale pi 16))
  let mesh := scale (divPos d (sub one d)) 50
  let hf := mul (rat (9*33*96^32) (64*factorial 32)) (expNeg (neg (scale pi 64)))
  let mode := overNat last (33*2^32)
  let qerr := add mesh hf
  let lower := sub retained qerr
  let upper := add (add retained qerr) mode
  let hypotheses := row.atoms.length == 10 && row.xden == 2^26 && row.wden == 2^26 &&
    row.atoms.all (fun (r,w) => r < row.xden && 0 < w) &&
    (row.atoms.map (·.2)).sum == row.wden &&
    below (fieldCap warnings (overNat (scale t 3) 2)) (rat 8 5) &&
    below (rat 1 5) (expNeg (rat (-8) 5)) &&
    (2*(4*64^2+32^2)*4 ≤ 9*(4*64^2)) &&
    below (rat 31 64) (sub (overNat pi 2) (rat 1 2)) &&
    ok lower && ok upper && ok mode && 0 ≤ mode.lo
  return ⟨hypotheses, mesh, hf, mode, ⟨lower.lo,upper.hi⟩⟩

def strongerDensity := rat 426678429403 (10^11)
def stronger (row : Trial) := scoreAt row strongerDensity
def printed (row : Trial) := scoreAt row row.right
def strongerPassed (c : Certificate) : Bool :=
  c.hypotheses && below (rat 255261 (10^18)) c.score &&
  below c.score (rat 256203 (10^18))
def printedPassed (c : Certificate) : Bool := c.hypotheses && pos c.score

def printBounds (a : I) : String :=
  if ok a then s!"{a.lo*10^25/unit}..{ceilDiv (a.hi*10^25) unit} e-25" else "invalid"

end SPA.ThreeScore
