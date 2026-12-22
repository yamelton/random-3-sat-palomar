module
public import TrackPower.Rule
import all TrackPower.Rule
@[expose] public section


/-! Instantiate the uniform proofs. Every candidate equation in this
file is checked when its declaration enters Lean's environment. -/
namespace TrackPower.Window.Gen
open Lean ThreeSat Cascade TrackMidpoint TrackMidpoint.Build TrackBatch
set_option maxHeartbeats 0
set_option maxRecDepth 8192
set_option Elab.async false

def bandParts (id : String) (s : ℕ) :=
  #[axis id, phaseFor id, mkConst `TrackSlope.roofBase, mkConst (topFor id),
    mkConst (nameFor id ++ `inlet), mkConst (spanName 0 s)]

def checkBand (id : String) (b : Band) : CoreM Unit := do
  let t ← IO.monoMsNow
  let v := nameFor id
  let ref := refFor id
  let c := mkConst (ref ++ `c)
  let cols ← TrackReference.Windows.Build.loadColumns (ref ++ `columns)
  inlet (v ++ `inlet) c cols
  let fields := bandParts id b.s
  let P := mkAppN (mkConst ``Prepared) fields
  let ks := fields ++ #[c,mkConst (ref ++ `bundle_ok),mkConst (Name.str `TrackSlope ("roof" ++ id ++ "_ok")),
    reflTrue,mkConst (v ++ `inlet.ok),proof (spanName 0 b.s)]
  prove (v ++ `prepared) P (mkAppN (mkConst ``certifyBand) ks)
  IO.println s!"{v}: inlet and evaluator checked in {(← IO.monoMsNow)-t} ms."
  (← IO.getStdout).flush

def spanArgs (id : String) :=
  #[axis id,phaseFor id,mkConst (nameFor id ++ `bags)]

def makeSpan (id : String) (i n : ℕ) (pf : Expr) : CoreM Unit := do
  let goal := mkAppN (mkConst ``Span) (spanArgs id ++ #[mkRawNatLit i,mkRawNatLit n])
  let name := Name.num (Name.num (nameFor id ++ `span) i) n
  prove name goal pf

def spanProof (id : String) (i n : ℕ) :=
  mkConst (Name.num (Name.num (nameFor id ++ `span) i) n)

def joinPF (id : String) (i n m : ℕ) (a b : Expr) :=
  mkAppN (mkConst ``moreRows) (spanArgs id ++ #[mkRawNatLit i,mkRawNatLit n,mkRawNatLit m,a,b])

def checkedRow (id : String) (b : Band) (d : FromBand) (k : ℕ) : CoreM Expr := do
  let (a,u) ← rowArgs d b k
  let mode := modeExpr u
  let du := duetExpr a.1 a.2
  let nm := nameFor id
  let i := mkRawNatLit k
  let p := front k
  let x := mkConst (bagAt nm k)
  let s := Name.num (nm ++ `row) k
  let args := bandParts id b.s ++ #[mkConst (nm ++ `prepared),i,mkConst p,du,mode,x,proof p,
    reflTrue,reflTrue,refl (mkConst ``Mode) mode,reflTrue,refl (mkConst ``Nat) (mkRawNatLit 0)]
  prove s (mkApp4 (mkConst ``Each) (axis id) (phaseFor id) i x)
    (ShareCommon.shareCommon' (mkAppN (mkConst ``verified) args))
  return mkAppN (mkConst ``oneRow) (spanArgs id ++ #[i,mkConst s])

partial def gatherPF (id : String) (i n : ℕ) (f : ℕ → Expr) : Expr :=
  if n ≤ 1 then f i else
    let m := n/2
    joinPF id i m (n-m) (gatherPF id i m f) (gatherPF id (i+m) (n-m) f)

def checkRows (id : String) (b : Band) (start width : ℕ) : CoreM Unit := do
  unless width > 0 && start+width ≤ b.r do throwError "Invalid front row range"
  let d ← fromBand id (start+width)
  let t ← IO.monoMsNow
  let mut ps := #[]
  for k in [start:start+width] do
    let time ← IO.monoMsNow
    let hb ← IO.getNumHeartbeats
    ps := ps.push (← checkedRow id b d k)
    if (k-start)%10 == 0 || k+1 == start+width then
      IO.println s!"Band {id} from {start}: {k-start+1}/{width} × {b.s} cells in {(← IO.monoMsNow)-t} ms, last {(← IO.monoMsNow)-time} ms, {(← IO.getNumHeartbeats)-hb} hb."
      (← IO.getStdout).flush
  makeSpan id start width (gatherPF id start width (fun i => ps[i-start]!))

def combine (id : String) (b : Band) (size : ℕ) : CoreM Unit := do
  unless 0 < size && 0 < b.r do throwError "Empty proof"
  let mut n := min size b.r
  let mut pf := spanProof id 0 n
  for _ in [:((b.r-1)/size)] do
    let len := min size (b.r-n)
    pf := joinPF id 0 n len pf (spanProof id n len)
    n := n+len
  let ty := mkAppN (mkConst ``Span) (spanArgs id ++ #[mkRawNatLit 0,mkRawNatLit b.r])
  prove (nameFor id ++ `covered) ty pf

end TrackPower.Window.Gen

