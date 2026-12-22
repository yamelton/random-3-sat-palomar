module
public import TrackSlope.Catalog
import all TrackSlope.Catalog
public import TrackSlope.FastExp
import all TrackSlope.FastExp
public import SatHigh
import all SatHigh
@[expose] public section


/-! One shared row for nonzero modes and one row per value of the
window gas for the zero mode. Each record occupies 152 bits. -/
namespace TrackSlope
open ThreeSat ThreeSat.Enclosure TrackTint
set_option maxHeartbeats 1500000
set_option maxRecDepth 8192

def unpackRoof (z k : ℕ) : Roof :=
  let p := slice 152 z k
  ⟨Nat.land p (2^52-1),Nat.shiftRight p 52⟩

def roofOf (base active : ℕ) (zero : Bool) (k : ℕ) :=
  unpackRoof (cond zero active base) k

noncomputable def checkRoof (gas : ℤ) (zero : Bool) (z k : ℕ) :=
  let y := unpackRoof z k
  Nat.beq (roofG gas zero k) y.g && testTop (fastPositive y.g) y.hi

structure ValidRoofs (gas : ℤ) (base active : ℕ) : Prop where
  normal : All (checkRoof 0 false base) 41
  zero : All (checkRoof gas true active) 41

private theorem unpack_eq {gas : ℤ} {zero : Bool} {z k : ℕ}
    (h : checkRoof gas zero z k = true) :
    Slope.roof levels gas zero k = (unpackRoof z k).val := by
  simp only [checkRoof,Bool.and_eq_true,Nat.beq_eq,fastPositive.correct] at h
  have he := top_eq h.2
  rw [positive_eq] at he
  rw [Slope.roof,roofG_eq,h.1,Slope.positive,he]
  rfl

theorem ValidRoofs.get {gas : ℤ} {base active : ℕ} (h : ValidRoofs gas base active)
    (zero : Bool) (k : ℕ) (hk : k < 41) :
    Slope.roof levels gas zero k = (roofOf base active zero k).val := by
  cases zero with
  | false =>
    rw [roofOf,cond_false]
    apply unpack_eq
    have e : roofG gas false k = roofG 0 false k := by
      simp only [roofG,Bool.false_eq_true,if_false]
    simpa only [checkRoof,e] using h.normal k hk
  | true =>
    rw [roofOf,cond_true]
    exact unpack_eq (h.zero k hk)

theorem ValidRoofs.atRoof {gas : ℤ} {base active : ℕ} (h : ValidRoofs gas base active)
    (p q : Weights.Key) (hq : q.1 < 41) :
    Slope.atRoof (Slope.ceils levels gas) p q =
      (roofOf base active (decide (p.1=0)) q.1).val := by
  rw [atRoof_eq _ _ _ hq,← roof_eq]
  exact h.get _ _ hq

namespace Build
open Lean TrackPower

def proposeRoof (c : Array ℕ) (gas : ℤ) (zero : Bool) : ℕ := Id.run do
  let mut w := 0
  for k in [0:41] do
    let v := c.getD (k+1) 0
    let g := if zero then max (c.getD k 0) (((v:ℤ)-gas).toNat) else v
    let slot := g + ((first (positive g)) <<< 52)
    w := w + (slot <<< (152*k))
  return w

def proposals (c : Array ℕ) (gas : ℤ) (g : Expr) (zero : Bool) (word : Name) : CoreM Unit := do
  let z := proposeRoof c gas zero
  TrackTint.Build.literal word z
  let b := mkConst (if zero then ``Bool.true else ``Bool.false)
  let test := mkApp3 (mkConst ``TrackSlope.checkRoof) g b (mkConst word)
  TrackTint.Build.prove (word ++ `checked) test 41 8

def roofs (gas : Array ℤ) : CoreM Unit := do
  let now ← IO.monoMsNow
  let .defnInfo d ← getConstInfo `TrackTint.t14 | throwError "Expected tolls."
  let .lit (.natVal t) := d.value | throwError "Expected toll numeral."
  let .defnInfo h ← getConstInfo `TrackMidpoint.tintRows | throwError "Expected packed shade."
  let mut r := h.value
  let mut c := #[]
  for i in [0:42] do
    let .lit (.natVal z) := r.getAppArgs[1]! | throwError "Expected shade numeral."
    let v := negPart (hiR (pointAt t z i 0))
    c := c.push v
    r := r.appArg!
  let base := `TrackSlope.roofBase
  proposals c 0 (mkApp (mkConst ``Int.ofNat) (mkRawNatLit 0)) false base
  for i in [0:gas.size] do
    let tag := if i < 10 then "0" ++ toString i else toString i
    let nm := Name.str `TrackSlope ("roof" ++ tag)
    let pr := Name.str `TrackSlope ("roof" ++ tag ++ "_ok")
    let band := Name.str `ThreeSat.Window ("band" ++ tag)
    let g := mkApp (mkConst ``Cascade.Band.gas) (mkConst band)
    proposals c (gas.getD i 0) g true nm
    let ty := mkApp3 (mkConst ``TrackSlope.ValidRoofs) g (mkConst base) (mkConst nm)
    let val := mkApp5 (mkConst ``TrackSlope.ValidRoofs.mk) g (mkConst base) (mkConst nm)
      (mkConst (base ++ `checked)) (mkConst (nm ++ `checked))
    addDecl (.thmDecl {name:=pr,levelParams:=[],type:=ty,value:=val})
  IO.println s!"Checked {(gas.size+1)*41} roofs in {(← IO.monoMsNow)-now} ms."

end Build
end TrackSlope
