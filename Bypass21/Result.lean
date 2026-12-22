module
public import Bypass21.SchurGen
import all Bypass21.SchurGen
public meta import Bypass21.SchurGen
public import Bypass21.Cov00
import all Bypass21.Cov00
public meta import Bypass21.Cov00
public import Bypass21.Cov01
import all Bypass21.Cov01
public meta import Bypass21.Cov01
public import Bypass21.GridPassed
import all Bypass21.GridPassed
public meta import Bypass21.GridPassed
public import Bypass21.Cov11
import all Bypass21.Cov11
public meta import Bypass21.Cov11
public import Bypass21.Upper
import all Bypass21.Upper
public meta import Bypass21.Upper
@[expose] public section

set_option Elab.async false
set_option maxHeartbeats 0
set_option maxRecDepth 8192
set_option pp.maxSteps 200

run_cmd Lean.Elab.Command.liftCoreM Bypass21.Schur.Generation.generate

namespace Bypass21
open ThreeSat ThreeSat.Info ThreeSat.Link

theorem tested : Tested :=
  Schur.passed (v:=Schur.sources) ⟨cov00,cov01,cov11⟩
    (r:=Schur.rows) Schur.rows.ok _ Schur.gram.valid

theorem high {E : Experiment} (hp : E.prior = process.data.ν) (h : E.Calibrated)
    (hs : Curvature.shortfall E.warning ≤ 98512/10^8) :
    E.difference process.rate rSP ≤ -(8/10^6)*Gap.distance E^2 :=
  high_of tested Grid.passed hp h hs

#print axioms tested
end Bypass21
