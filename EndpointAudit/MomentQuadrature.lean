module
public import EndpointAudit.SiteQuadrature
import all EndpointAudit.SiteQuadrature
public import GlobalAudit.GramData
import all GlobalAudit.GramData
@[expose] public section


namespace SPA.MomentQuadrature
open SiteQuadrature

/-- The table starts at coefficient zero. Its last entry supplies the
next coefficient, so every frequency needs only a single pass. -/
def tick (a : PairI) (n j h : Nat) : PairI :=
  let z : PairI := ⟨sub (whole (h-1)) (rat n 2),neg (rat j 16)⟩
  let v := times a z
  ⟨overNat v.re h,overNat v.im h⟩

def coeffTable (n j : Nat) : Nat → Array PairI
  | 0 => #[⟨one,zero⟩]
  | R+1 =>
    let prev := coeffTable n j R
    prev.push (tick prev[R]! n j (R+1))

def harmonic : Nat → I
  | 0 => zero
  | h+1 => add (harmonic h) (rat 1 (h+1))

def nodeMoments (n j R : Nat) (psi : I) : Array I :=
  let den := if j=0 then 64 else 32
  if n=0 && j=0 then
    Array.ofFn fun i : Fin R => neg (overNat (divPos (scale (harmonic i.val) 2) pi) den)
  else
    let c := coeffTable n j R
    let v := overNat (mul (weight n j) psi) den
    Array.ofFn fun i : Fin R => scale (mul v c[i.val+1]!.re) (i.val+1)

structure MomentRow where
  values : Array I
  atZero : I
  valid : Bool
  deriving Inhabited

def momentRow (ms : Array Mark) (rate : I) (n R : Nat) : MomentRow :=
  let psi := (columns ms n).map (damp rate)
  let cells := Array.ofFn fun j : Fin 1025 => nodeMoments n j.val R psi[j.val]!
  ⟨Array.ofFn (fun i : Fin R => sum 1025 fun j => cells[j]![i.val]!),psi[0]!,psi.all ok⟩

def symmetric (e : I) : I := if ok e && 0≤e.lo then ⟨-e.hi,e.hi⟩ else invalid

def radius (rows : Array MomentRow) : I :=
  add (overNat (scale rows[24]!.atZero 4) (2^12)) (rat 1 (10^15))

def updated (rows : Array MomentRow) (R : Nat) : Array I :=
  let err := radius rows
  Array.ofFn fun i : Fin R =>
    add (add (rat 1 2) (sum 25 fun n => rows[n]!.values[i.val]!)) (symmetric err)

def momentCeiling (k h : Nat) : I :=
  if k=5 then
    if h-1<Global.headSize then ThreeBox.upperPt Global.boundsFive.upper[h-1]!
    else rat 7 (8*h)
  else
    let eps := rat (121*k) (100*2^k)
    add (overNat eps 2) (overNat (sub one eps) (2^h))

def residual (r : Trial) (y : Array I) (R : Nat) : I :=
  let xs := atoms r
  let head := sum R fun j =>
    let d := sub y[j]! (moment xs (j+1))
    overNat (mul (powI (momentCeiling r.k (j+1)) (r.k-2)) (mul d d)) (j+1)
  let v := maxI (cap y[R-1]! 0 unit) (moment xs (R+1))
  let tail := overNat (mul (mul v v) (powI (rat 1 R) (r.k-2))) (r.k-2)
  add head tail

/-- Evaluate at the left endpoint itself. An accepted row bounds both
the true trial score and the distance from the trial law to its update. -/
def leftTest (r : Trial) (R : Nat) : Bool :=
  let t := r.left
  let rate := overNat (scale t r.k) 2
  let xs := products (atoms r) (r.k-1)
  let ms := makeMarks xs
  let rows := Array.ofFn fun n : Fin 25 => momentRow ms rate n.val R
  let y := updated rows R
  let s := retained r t 24
  let se := add (overNat rows[24]!.atZero ((2^24)*25)) (rat 1 (10^18))
  let q := qBound r.k
  let gain := divPos (mul (scale t (choose r.k 2)) (residual r y R)) (sub one q)
  0<R && R≤256 && rows.all (·.valid) && 0≤(radius rows).lo && s.2 &&
    atMost (fieldCap xs rate) (rat 8 5) && below q one && below (add (add s.1 se) gain) zero

end SPA.MomentQuadrature
