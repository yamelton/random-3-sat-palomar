module
public import TrackSlope.PricePlans
import all TrackSlope.PricePlans
public import TrackPower.Check
import all TrackPower.Check
public import TrackPower.Locations
import all TrackPower.Locations
@[expose] public section


/-! The only difference from the standard checker is the selected
rear evaluator. The same row predicates, literal proposals, front
locations and interval-assembly lemmas apply. -/
namespace TrackSlope.Priced
open Lean ThreeSat Cascade TrackMidpoint TrackMidpoint.Build TrackPower.Window
set_option maxHeartbeats 0
set_option maxRecDepth 8192
set_option Elab.async false

def bandParts (id : String) (s : ℕ) :=
  #[Gen.axis id, Gen.phaseFor id, mkConst `TrackSlope.roofBase, mkConst (Gen.topFor id),
    mkConst (Gen.nameFor id ++ `inlet), mkConst (spanName 0 s)]

def checkBand (id : String) (b : Band) : CoreM Unit := do
  let t ← IO.monoMsNow
  let v := Gen.nameFor id
  let ref := Gen.refFor id
  let c := mkConst (ref ++ `c)
  let cols ← TrackReference.Windows.Build.loadColumns (ref ++ `columns)
  Gen.inlet (v ++ `inlet) c cols
  let fields := bandParts id b.s
  let P := mkAppN (mkConst ``Prepared) fields
  let ks := fields ++ #[c,mkConst (ref ++ `bundle_ok),mkConst (Name.str `TrackSlope ("roof" ++ id ++ "_ok")),
    reflTrue,mkConst (v ++ `inlet.ok),Gen.proof (spanName 0 b.s)]
  prove (v ++ `prepared) P (mkAppN (mkConst ``certifyBand) ks)
  IO.println s!"{v}: inlet and evaluator checked in {(← IO.monoMsNow)-t} ms."
  (← IO.getStdout).flush

def checkedRow (id : String) (b : Band) (d : Gen.FromBand) (k : ℕ) : CoreM Expr := do
  let (a,u) ← Gen.rowArgs d b k
  let mode := Gen.modeExpr u
  let du := Gen.duetExpr a.1 a.2
  let nm := Gen.nameFor id
  let i := mkRawNatLit k
  let p := Gen.front k
  let x := mkConst (Gen.bagAt nm k)
  let s := Name.num (nm ++ `row) k
  let args := bandParts id b.s ++ #[mkConst (nm ++ `prepared),i,mkConst p,du,mode,x,Gen.proof p,
    reflTrue,reflTrue,refl (mkConst ``Mode) mode,reflTrue,refl (mkConst ``Nat) (mkRawNatLit 0)]
  prove s (mkApp4 (mkConst ``Each) (Gen.axis id) (Gen.phaseFor id) i x)
    (ShareCommon.shareCommon' (mkAppN (mkConst ``verified) args))
  return mkAppN (mkConst ``oneRow) (Gen.spanArgs id ++ #[i,mkConst s])

def checkRows (id : String) (b : Band) (start width : ℕ) : CoreM Unit := do
  unless width > 0 && start+width ≤ b.r do throwError "Invalid front row range"
  let d ← Gen.fromBand id (start+width)
  let t ← IO.monoMsNow
  let mut ps := #[]
  for k in [start:start+width] do
    let time ← IO.monoMsNow
    let hb ← IO.getNumHeartbeats
    ps := ps.push (← checkedRow id b d k)
    if (k-start)%10 == 0 || k+1 == start+width then
      IO.println s!"Band {id} from {start}: {k-start+1}/{width} × {b.s} cells in {(← IO.monoMsNow)-t} ms, last {(← IO.monoMsNow)-time} ms, {(← IO.getNumHeartbeats)-hb} hb."
      (← IO.getStdout).flush
  Gen.makeSpan id start width (Gen.gatherPF id start width (fun i => ps[i-start]!))

end TrackSlope.Priced
