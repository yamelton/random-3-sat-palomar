module
public import TrackMidpoint.LowEmit
import all TrackMidpoint.LowEmit
@[expose] public section


/-! The numerator of each retained coordinate is shared by all bands.
Compute and certify it once. Each window multiplies it by a certified
diagonal entry from its own grid. -/
namespace TrackMidpoint.Low.Shared
open Lean ThreeSat Packet Cascade TrackBatch
set_option Elab.async false
set_option maxHeartbeats 0
set_option maxRecDepth 8192

def Numerator (i m : Nat) := (m:Int) = fNum left right (i/5) (i%5)

theorem bound (d : Mat) (i : Nat) (u : Factor) (a : Nat)
    (ha : Numerator i a) (hd : u.d = d (i/5) (i%5)) (hm : u.m = Nat.mul a u.d) :
    FactorOK d i u := by
  refine ⟨hd,?_⟩
  change u.m = a * u.d at hm
  rw [hm,Nat.cast_mul]
  exact congrArg (fun z : Int => z * u.d) ha

def name (i : Nat) := Name.num `TrackMidpoint.Low.Shared.numerator i

def setup : CoreM Unit := do
  let t ← IO.monoMsNow
  for i in [:830] do
    let x := (fNum left right (i/5) (i%5)).toNat
    let P := mkApp (mkConst ``Numerator) (mkRawNatLit i)
    let h := Build.refl (mkConst ``Int) (mkApp (mkConst ``Int.ofNat) (mkRawNatLit x))
    let _ ← Index.Build.certified (name i) (mkConst ``Nat) P (mkRawNatLit x) h
  IO.println s!"Verified 830 shared numerators in {(← IO.monoMsNow)-t}ms"

def certifyFactors (group : Name) (d : Expr) (values : Array Nat) :
    CoreM (Array Factor) := do
  let t₀ ← IO.monoMsNow
  if values.size != 830 then throwError "expected 830 factors"
  let pred := mkApp (mkConst ``FactorOK) d
  let ty := mkConst ``Factor
  let label := group ++ `factors
  let mut out := #[]
  let mut xs := #[]
  for i in [:830] do
    let m ← Build.literal (← Index.Build.readDefinition (name i))
    let u : Factor := ⟨values[i]!, m*values[i]!⟩
    out := out.push u
    let id := Name.num label i
    let q := mkRawNatLit i
    let val := mkApp2 (mkConst ``Factor.mk) (mkRawNatLit u.d) (mkRawNatLit u.m)
    let pr := mkApp7 (mkConst ``bound) d q (mkConst id) (mkConst (name i)) (mkConst (name i ++ `ok))
      (Build.refl (mkConst ``Nat) (mkRawNatLit u.d))
      (Build.refl (mkConst ``Nat) (mkRawNatLit u.m))
    xs := xs.push (← Index.Build.certified id ty (mkApp pred q) val pr)
  let _ ← Index.Build.table label ty pred xs
  IO.println s!"{group} checked {xs.size} factors in {(← IO.monoMsNow)-t₀}ms"
  (← IO.getStdout).flush
  return out

#print axioms bound
end TrackMidpoint.Low.Shared
