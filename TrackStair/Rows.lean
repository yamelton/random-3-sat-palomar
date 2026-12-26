module
public import TrackStair.Cert
import all TrackStair.Cert
public import TrackStair.Proposals
import all TrackStair.Proposals
public import TrackSlope.Split
import all TrackSlope.Split
@[expose] public section


/-! Traverse the original binary partition, retaining a whole left
child before using any part of the right child. Each cut is checked
against the independent coverage specification. -/
namespace TrackStair.Build
open Lean ThreeSat Cascade TrackPower TrackPower.Window TrackPower.Window.Gen
open TrackMidpoint TrackMidpoint.Build TrackBatch TrackSlope
set_option maxHeartbeats 0
set_option maxRecDepth 8192
set_option Elab.async false
set_option pp.maxSteps 5000


def lengthsFor (id : String) : Expr := mkConst (widths id)
def valuesFor (id : String) : Expr := mkConst (root id ++ `bags)
def fields (id : String) : Array Expr :=
  #[Gen.axis (bandID id),Gen.phaseFor (bandID id),lengthsFor id,mkConst (full id),valuesFor id]

structure Slice where
  program : Expr
  law : Expr
  value : Expr
  proof : Expr
  next : Nat

/-- Emit only the fragment used at a given leaf. The final leaf can be
evaluated in the aggregate check itself. Both cases prove the same equality. -/
partial def stairTree (nm : Name) (u q : Expr) (z index start n keep : ℕ)
    (last : Bool) : CoreM Slice := do
  let N := mkRawNatLit
  unless 0 < keep && keep ≤ n do throwError "Empty or oversized prefix"
  if n ≤ Fragments.width then
    unless keep == n do throwError "Cut inside a fragment at {start}"
    let key := TrackSlope.Split.fragName start n
    let f := mkConst key
    let app := mkApp f u
    if last then
      return ⟨f,Gen.proof key,app,refl (mkConst ``Bag) app,index+1⟩
    let part := (z >>> (Fragments.bits*index)) &&& ((1 <<< Fragments.bits)-1)
    let x := mkApp5 (mkConst ``Fragments.take) q (N part) (N 0) (N start) (N n)
    let eqn := Name.num nm index
    prove eqn (eq (mkConst ``Bag) app x) (mkApp3 (mkConst ``Gen.eqBag_eq) app x reflTrue)
    return ⟨f,Gen.proof key,x,mkConst eqn,index+1⟩
  let d := (n/40)*20
  if keep ≤ d then return ← stairTree nm u q z index start d keep last
  let a ← stairTree nm u q z index start d d false
  let b ← stairTree nm u q z a.next (start+d) (n-d) (keep-d) last
  let x := mkApp3 (mkConst ``Bag.join) (N d) a.value b.value
  let pr := mkApp9 (mkConst ``TrackSlope.Split.node) (N d) (N (keep-d)) a.program b.program u
    a.value b.value a.proof b.proof
  if keep == n then
    let key := TrackSlope.Split.fragName start n
    return ⟨mkConst key,Gen.proof key,x,pr,b.next⟩
  let f := mkApp4 (mkConst ``glue) (N d) (N (keep-d)) a.program b.program
  let g := mkApp7 (mkConst ``glued) (N start) (N d) (N (keep-d)) a.program b.program a.law b.law
  return ⟨f,g,x,pr,b.next⟩

theorem skipped (b : Band) (F : Phase.Table) (q k : ℕ) :
    Each b F 0 q k Bag.empty := by
  refine ⟨Bag.Valid.zero _ _ _, rfl, Nat.zero_le _, ?_⟩
  simp [crop, Bag.empty]

def row (id : String) (b : Band) (d : Gen.FromBand) (k n : ℕ) : CoreM Expr := do
  let orig := nameFor (bandID id)
  let nm := root id
  let N := mkRawNatLit
  let i := N k
  let p := Gen.front k
  let x := mkConst (Gen.bagAt nm k)
  let s := Name.num (nm ++ `row) k
  if n == 0 then
    let pf := mkApp4 (mkConst ``skipped) (Gen.axis (bandID id)) (Gen.phaseFor (bandID id))
      (mkConst (.num (orig ++ `prices) k)) i
    return mkAppN (mkConst ``TrackStair.oneRow) (fields id ++ #[i,pf])
  let (a,m) ← Gen.rowArgs d b k
  let u := s ++ `mode
  declare u (mkConst ``Mode) (Gen.modeExpr m)
  let mode := mkConst u
  let q := mkConst (.num (orig ++ `prices) k)
  let z ← Gen.readN (← pieceName id k)
  let r ← stairTree (s ++ `part) mode q z 0 0 b.s n true
  let h := mkApp6 (mkConst ``TrackSlope.Split.root) r.program mode r.value x r.proof reflTrue
  let du := Gen.duetExpr a.1 a.2
  -- Earlier bands may have Prepared for the original evaluator. Its
  -- full program need not coincide with the priced prefix program.
  let t := (← getConstInfo (orig ++ `prepared)).type
  unless t.isAppOfArity ``TrackPower.Window.Prepared 6 do
    throwError "Unexpected Prepared statement for {id}"
  let args := t.getAppArgs ++ #[mkConst (orig ++ `prepared),r.program,N n,r.law,reflTrue,
    i,mkConst p,du,mode,q,x,Gen.proof p,reflTrue,reflTrue,refl (mkConst ``Mode) mode,h,
    refl (mkConst ``Nat) (N 0),refl (mkConst ``Nat) (mkConst (.num (nm ++ `prices) k))]
  let ty := mkApp6 (mkConst ``TrackStair.Each) (Gen.axis (bandID id)) (Gen.phaseFor (bandID id))
    (mkApp (lengthsFor id) i) q i x
  prove s ty (ShareCommon.shareCommon' (mkAppN (mkConst ``TrackStair.verified) args))
  return mkAppN (mkConst ``TrackStair.oneRow) (fields id ++ #[i,mkConst s])

def joinPF (id : String) (i n d : ℕ) (a b : Expr) :=
  mkAppN (mkConst ``TrackStair.moreRows) (fields id ++ #[mkRawNatLit i,mkRawNatLit n,mkRawNatLit d,a,b])

partial def gatherPF (id : String) (i n : ℕ) (f : ℕ → Expr) : Expr :=
  if n ≤ 1 then f i else
    let m := n/2
    joinPF id i m (n-m) (gatherPF id i m f) (gatherPF id (i+m) (n-m) f)

def spanName (id : String) (i n : ℕ) := Name.num (Name.num (root id ++ `span) i) n

def checkRows (id : String) (b : Band) (sizes : Array Nat) (start width : ℕ) : CoreM Unit := do
  unless width > 0 && start+width ≤ b.r do throwError "Invalid front row range"
  let d ← Gen.fromBand (bandID id) (start+width)
  let t ← IO.monoMsNow
  let mut ps := #[]
  let mut total := 0
  for k in [start:start+width] do
    let n := sizes.getD (k/64) 0
    ps := ps.push (← row id b d k n)
    total := total+n
    if (k-start)%20 == 0 || k+1 == start+width then
      IO.println s!"Masked band {id} from {start}: {k-start+1}/{width} rows, {total} cells in {(← IO.monoMsNow)-t} ms."
      (← IO.getStdout).flush
  let goal := mkAppN (mkConst ``TrackStair.Span) (fields id ++ #[mkRawNatLit start,mkRawNatLit width])
  prove (spanName id start width) goal (gatherPF id start width (fun i => ps[i-start]!))

def combine (id : String) (b : Band) (ranges : List (ℕ × ℕ)) : CoreM Unit := do
  let (0,c) :: tail := ranges | throwError "No initial span"
  let mut n := c
  let mut pf := mkConst (spanName id 0 c)
  for (i,len) in tail do
    unless i==n && len>0 do throwError "Broken partition"
    pf := joinPF id 0 n len pf (mkConst (spanName id i len))
    n := n+len
  unless n==b.r do throwError "Incomplete partition"
  let ty := mkAppN (mkConst ``TrackStair.Span) (fields id ++ #[mkRawNatLit 0,mkRawNatLit b.r])
  prove (root id ++ `covered) ty pf

end TrackStair.Build
