module
public import TrackQuadrature.Engine
import all TrackQuadrature.Engine
public meta import TrackQuadrature.Engine
@[expose] public section


namespace TrackQuadrature
open Lean SPA
set_option maxHeartbeats 0
set_option maxRecDepth 8192
set_option Elab.async false

open Kernel in
run_cmd Lean.Elab.Command.liftCoreM do
  let a := mkConst ``A
  let b := mkConst ``B
  lit `TrackQuadrature.lnTwo a (mkConst ``B.twoLog) (aE B.twoLog)
  lit `TrackQuadrature.piSigned a (mkConst ``mach) (aE mach)
  lit `TrackQuadrature.piN b (mkApp (mkConst ``A.asB) (mkConst `TrackQuadrature.piSigned)) (bE mach.asB)
  lit `TrackQuadrature.rootN b (mkApp (mkConst ``meshRoot) (mkConst `TrackQuadrature.piN))
    (bE (meshRoot mach.asB))

theorem logExact : A.R lnTwo ln2 := by rw [←lnTwo.eq]; exact B.twoLog_ok
theorem piExact : B.R piN pi := by
  have h : A.R piSigned pi := by rw [←piSigned.eq]; exact mach_ok
  rw [←piN.eq]
  exact h.asB (by decide)
theorem piPos : 0 < piN.l := by decide
theorem rootExact : B.R rootN (expNeg (neg (overNat pi 16))) := by
  rw [←rootN.eq]
  exact meshRoot_ok piExact

run_cmd Lean.Elab.Command.liftCoreM do
  Kernel.yes `TrackQuadrature.gridExact (mkApp (mkConst ``validGrid) (mkConst ``rootN))

noncomputable def setup (k : ℕ) (t : B) (h : Header) : Data := ⟨k,t,piN,lnTwo,rootN,h⟩
theorem setup_ok {h : Header} {r : Trial} (hh : Header.R h r) {q : B} {t : I}
    (ht : B.R q t) : Data.R (setup r.k q h) r t :=
  ⟨rfl,ht,piExact,piPos,logExact,rootExact,gridExact,hh⟩

#print axioms TrackQuadrature.setup_ok
end TrackQuadrature
