module
public import TrackSlope.Lookup
import all TrackSlope.Lookup
public import TrackSlope.Ball
import all TrackSlope.Ball
public import TrackTint.Matrix
import all TrackTint.Matrix
public import TrackTint.Level
import all TrackTint.Level
@[expose] public section


/-! Packed catalog records for the shared grid. Each record contains
the two fixed coefficients, the upper exponential and its error. -/
namespace TrackSlope
open ThreeSat ThreeSat.Enclosure TrackStability TrackPower
set_option maxHeartbeats 1500000
set_option maxRecDepth 8192
set_option exponentiation.threshold 512

def levels := Tint.levels Tint.shade

def fields (z : ℕ) : Fixed :=
  ⟨Nat.land z (2^52-1),Nat.land (Nat.shiftRight z 52) (2^48-1),
    Nat.land (Nat.shiftRight z 100) (2^98-1),Nat.shiftRight z 198⟩

def packed (r : ℕ → ℕ) (j k : ℕ) := fields (TrackTint.slice 208 (r j) k)

def fixedInput (t b : ℕ) (x : Fixed) :=
  Nat.beq x.u t && Nat.ble t b && Nat.ble t anchor && Nat.beq x.e (lower (2^46) (b-t))

noncomputable def checkFixed (r : ℕ → ℕ) (j k : ℕ) :=
  let x := packed r j k
  fixedInput (TrackTint.top j k) (TrackTint.bot j k) x

def checkExp (r : ℕ → ℕ) (j k : ℕ) :=
  let x := packed r j k
  testUp (positive x.u) ⟨x.hi,x.err⟩

theorem packed_eq {r : ℕ → ℕ} (ht : TrackTint.Matrix (checkFixed r) 729 81)
    (he : TrackTint.Matrix (checkExp r) 729 81) (j k : ℕ) (hj : j < 81) (hk : k < 729) :
    Radar.get (Radar.get (Slope.catalog levels) j) k = (packed r j k).val ∧
      (packed r j k).u ≤ anchor := by
  have hw := ht j hj k hk
  simp only [checkFixed,fixedInput,Bool.and_eq_true,Nat.beq_eq,Nat.ble_eq] at hw
  refine ⟨?_,by rw [hw.1.1.1]; exact hw.1.2⟩
  have h := up_eq (he j hj k hk)
  rw [positive_eq] at h
  have hv : Slope.positive (-((packed r j k).u:ℤ)) =
      (Up.mk (packed r j k).hi (packed r j k).err).val := h
  have hc : Tint.top levels j k = -((packed r j k).u:ℤ) := by
    rw [hw.1.1.1]
    exact (TrackTint.top_eq j k).symm
  have hb : Tint.bot levels j k = -(TrackTint.bot j k:ℤ) := (TrackTint.bot_eq j k).symm
  have hu : min Tint.R (-((packed r j k).u:ℤ)-(-(TrackTint.bot j k:ℤ))) =
      ((packed r j k).e:ℤ) := by
    rw [hw.2,lower_cast,Int.natCast_sub hw.1.1.2,hw.1.1.1,
      show Tint.R = ((2^46:ℕ):ℤ) by decide +kernel]
    rw [sub_neg_eq_add,add_comm,← sub_eq_add_neg]
  rw [Slope.catalog,Tint.J,Tint.K,TrackTint.arr_lookup _ hj,TrackTint.arr_lookup _ hk,Slope.fixed,hc,hb,hv,hu]
  rfl

noncomputable def roofG (gas : ℤ) (zero : Bool) (k : ℕ) :=
  let v := TrackTint.ceiling (k+1)
  if zero then max (TrackTint.ceiling k) (((v:ℤ)-gas).toNat) else v

noncomputable def roof (gas : ℤ) (zero : Bool) (k : ℕ) : Roof :=
  let g := roofG gas zero k
  ⟨g, first (positive g)⟩

theorem roofG_eq (gas : ℤ) (zero : Bool) (k : ℕ) :
    Tint.roof levels gas zero k = -(roofG gas zero k:ℤ) := by
  simp only [Tint.roof,levels,← TrackTint.ceiling_eq,roofG]
  cases zero <;> simp only [Bool.false_eq_true,if_false,if_true] <;> omega

theorem roof_eq (gas : ℤ) (zero : Bool) (k : ℕ) :
    Slope.roof levels gas zero k = (roof gas zero k).val := by
  rw [Slope.roof,roofG_eq,positive_top]
  rfl

theorem atRoof_eq (gas : ℤ) (p q : Weights.Key) (hq : q.1 < 41) :
    Slope.atRoof (Slope.ceils levels gas) p q =
      (roof gas (decide (p.1=0)) q.1).val := by
  unfold Slope.atRoof Slope.ceils
  by_cases hp : p.1=0 <;> simp only [hp,if_pos,if_neg,if_false,if_true,decide_true,decide_false,
    TrackTint.arr_lookup _ hq,roof_eq]

namespace Build
open Lean TrackTint

def pointAt (t z j k : ℕ) :=
  let a := TrackMidpoint.Packed.piece z k
  rate.mul (((ball a).grow (budget t j k)).sub B.one)

def proposeRow (t z j : ℕ) : ℕ := Id.run do
  let lim := negPart (hiR (pointAt t z j 0))
  let mut w := 0
  for k in [0:729] do
    let v := pointAt t z j k
    let u := max lim (negPart (hiR v))
    let b := min (26*R) (negPart (loR v))
    let e := min R (b-u)
    let y := positive u
    let h := first y
    let err := h-last y
    let slot := u + (e <<< 52) + (h <<< 100) + (err <<< 198)
    w := w + (slot <<< (208*k))
  return w

def catalog (rows sel : Name) : CoreM Unit := do
  let .defnInfo d ← getConstInfo `TrackTint.t14 | throwError "Expected tolls."
  let .lit (.natVal t) := d.value | throwError "Expected toll numeral."
  let .defnInfo h ← getConstInfo `TrackMidpoint.tintRows | throwError "Expected packed shade."
  let mut r := h.value
  let mut a := #[]
  for i in [0:81] do
    let .lit (.natVal z) := r.getAppArgs[1]! | throwError "Expected shade numeral."
    let w := proposeRow t z i
    a := a.push w
    r := r.appArg!
  TrackTint.Build.save rows a
  Lookup.numbers sel rows 81

end Build
end TrackSlope
