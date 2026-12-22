module
public import TrackStair.Proposals
import all TrackStair.Proposals
@[expose] public section


/-! For old inputs without fragment proposals, generate just the retained
fragments. The subsequent proofs check every used field. -/
namespace TrackStair.Build
open Lean ThreeSat Cascade TrackPower TrackPower.Window TrackPower.Window.Gen
open TrackMidpoint TrackMidpoint.Build TrackBatch TrackSlope
set_option maxHeartbeats 0
set_option maxRecDepth 8192
set_option Elab.async false
set_option pp.maxSteps 5000


def addPieces (id : String) (b : Band) (sizes : Array ℕ) : CoreM Unit := do
  let start ← IO.monoMsNow
  let c ← Gen.prepare b.s
  let d ← Gen.fromBand (bandID id) b.r
  let lens := parts b.s
  let mut total := 0
  for i in [0:b.r] do
    let kept := sizes.getD (i/64) 0
    let mut word := 0
    if kept > 0 then
      let (_,m) ← Gen.rowArgs d b i
      let mut a := 0
      for n in lens, j in [0:lens.size] do
        if a ≥ kept then break
        let z := Fragments.pack (Gen.pairCandidate c m a n)
        word := word + (z <<< (j*Fragments.bits))
        a := a+n
      unless a == kept do throwError "Incomplete fragment {i}"
    Fragments.declarePieces (root id) i word
    total := total+kept
  IO.println s!"{id}: additional proposals for {total} cells in {(← IO.monoMsNow)-start}ms."

end TrackStair.Build
