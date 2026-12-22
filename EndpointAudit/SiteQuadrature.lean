module
public import CertifiedDecision
public import EndpointAudit.MarkGuards
import all EndpointAudit.MarkGuards
public meta import EndpointAudit.MarkGuards
@[expose] public section


namespace SPA.SiteQuadrature

/-- A direct finite sum for the printed trial laws. Each damping column is
evaluated once and shared by its range check and by the quadrature. -/
def masses (ms : Array Mark) : Nat → Array I
  | 0 => ms.map (·.weight)
  | n+1 => (masses ms n).mapIdx fun i a => mul a ms[i]!.root

def columns (ms : Array Mark) (n : Nat) : Array I :=
  let amplitude := masses ms n
  forIn (m:=Id) [:ms.size] (Array.replicate 1025 zero) fun i sums =>
    .yield (forIn (m:=Id) [:1025] sums fun j s =>
      .yield (s.modify j (add · (mul amplitude[i]! ms[i]!.cosines[j]!))))

def damp (rate x : I) : I :=
  let e := scale (mul rate (sub x one)) 2
  expNeg (cap e e.lo 0)

def weight : Nat → Nat → I
  | 0,j =>
    if j=0 then zero else
    let u := decayGrid[j]!
    divPos (scale u 4) (mul (rat j 16) (sub one (mul u u)))
  | 1,j =>
    if j=0 then whole 2 else
    let u := decayGrid[j]!
    divPos (scale u 4) (add one (mul u u))
  | n+2,j =>
    if n=0 && j=0 then recipPos pi else
    mul (weight n j) (rat (64*n*n+j*j) (256*(n+1)*(n+2)))

def nodeValue (rate ey2 psi : I) (n j : Nat) : I :=
  let den := if j=0 then 64 else 32
  if n=0 && j=0 then neg (overNat (divPos (scale (mul rate ey2) 2) pi) den) else
  overNat (mul (weight n j) (if n=0 then sub psi one else psi)) den

def sum (N : Nat) (f : Nat → I) : I :=
  forIn (m:=Id) [:N] zero (fun j a => .yield (add a (f j)))

def row (ms : Array Mark) (rate ey2 : I) (n : Nat) : I × Bool :=
  let psi := (columns ms n).map (damp rate)
  (sum 1025 (fun j => nodeValue rate ey2 psi[j]! n j),psi.all ok)

def retained (r : Trial) (t : I) (N : Nat) : I × Bool :=
  let w := products (atoms r) (r.k-1)
  let rate := overNat (scale t r.k) 2
  let ey := expectation w logCost
  let ey2 := expectation w fun p => powI (logCost p) 2
  let clause := expectation (products (atoms r) r.k) logCost
  let ms := makeMarks w
  let rows := Array.ofFn fun i : Fin (N+1) => row ms rate ey2 i.val
  let base := sub (sub (mul rate ey) ln2) (mul (scale t (r.k-1)) clause)
  (add base (sum (N+1) fun n => rows[n]!.1),rows.all (·.2))

def certifiesPositive (r : Trial) (t : I) : Bool :=
  let result := retained r t 32
  result.2 && below (rat 1 (10^18)) result.1 &&
    atMost (fieldCap (products (atoms r) (r.k-1)) (overNat (scale t r.k) 2)) (rat 8 5)

theorem constants_valid : ok ln2=true ∧ ok (recipPos pi)=true ∧ 0<pi.lo := by record_decision

end SPA.SiteQuadrature
