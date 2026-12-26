module
public import TrackPower.Ribbon
import all TrackPower.Ribbon
@[expose] public section

/-!
Run both the original and accelerated checks. Also check the branch
conditions directly so that a complete fallback cannot mask a problem.
Sample zero must take the old path. All other selected samples must meet
the ray, word, phase and budget bounds.
-/
namespace PortTests.EnergyTrial
open Lean TrackPower TrackPower.Signal TrackPower.Signal.Emit
set_option Elab.async false
set_option maxHeartbeats 0
set_option maxRecDepth 8192
set_option exponentiation.threshold 2048

def path (a : Bool) (p : Painter) (f : Rays) (g : Phases) (n cut limit : Nat)
    (fast : Cost) (expected : Bool) (k : Nat) :=
  let w := base true k
  let y := pack (render p false w)
  let h := bankH (illum f w)
  let z := rotate g w
  let u := bankR z
  let v := bankI z
  let b := word 0 (anchor a w)
  let ok := TrackMidpoint.Energy.guard n cut y h u v b
  bif expected then ok && Nat.ble (fast y h u v b) limit else !ok

def compare (a : Bool) (samples : List Nat) : CoreM Unit := do
  let args := (sample a false true).getAppArgs
  let p := mkAppN (mkConst ``stream) args
  let name := TrackMidpoint.Energy.Generate.root (!a)
  let e ← TrackBatch.Index.Build.readDefinition name
  unless e.isAppOfArity ``TrackMidpoint.Energy.screen 5 do throwError "expected screened cost"
  let #[n,cut,limit,_,fast] := e.getAppArgs | throwError "missing cost inputs"
  for i in samples do
    let label := Name.mkSimple s!"sample{i}"
    let nm := group a ++ label
    let t ← IO.monoMsNow
    let hb ← IO.getNumHeartbeats
    Make.proveRange (nm ++ `original) p i 1 1
    let h ← IO.getNumHeartbeats
    let tc ← IO.monoMsNow
    ribbon label a false true i 1
    let tt ← IO.monoMsNow
    IO.println s!"{group a} sample {i} original {tc-t} ms {h-hb} heartbeats, screened {tt-tc} ms {(← IO.getNumHeartbeats)-h} heartbeats"
    let test := mkApp9 (mkConst ``path) args[0]! args[3]! args[4]! args[5]!
      n cut limit fast (Make.bool (i != 0))
    Make.proveRange (nm ++ `path) test i 1 1

end PortTests.EnergyTrial
