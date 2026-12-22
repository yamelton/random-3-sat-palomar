module
public import TrackReference.WindowBase
import all TrackReference.WindowBase
public import TrackReference.WindowRows
import all TrackReference.WindowRows
public import TrackReference.WindowCap
import all TrackReference.WindowCap
public import TrackMidpoint.Packed
import all TrackMidpoint.Packed
@[expose] public section


namespace TrackReference.Windows
open ThreeSat Packet Enclosure TrackPower TrackPower.Moment TrackPower.Window TrackStability
open ThreeSat.Cascade (Band)
set_option maxHeartbeats 450000
set_option maxRecDepth 8192
set_option exponentiation.threshold 512

def rate : Q := ⟨Phase.rateBox.mid.toNat,Phase.rateBox.err.toNat⟩
theorem rate_eq : asBox rate = Phase.rateBox := by rfl

def variation (a b : Node) (u : ℕ × ℕ) (x : ℕ) :=
  let v := frac x R
  let t := a.scale.mul b.scale false
  let y := ((v.mul v false).into false).sub ((positive u).into false)
  (rate.into false).mul ((t.into false).mul y)

theorem variation_eq (a b : Node) (u : ℕ × ℕ) (x : ℕ) :
    (variation a b u x).val =
      Phase.rateBox * (a.val.scale*b.val.scale*
        (Box.rat x Tint.R*Box.rat x Tint.R-interval u)) := by
  simp only [variation,B.val_mul,B.val_sub,as_into,rate_eq,as_mul,scale_eq,
    as_frac,as_positive]
  rfl

def center (f : B) : Z := (f.c.smul (2^47)).byNat d
def bounded (f : B) := Nat.ble (center f).n (Nat.add (center f).p (2^54))
def biased (f : B) := Nat.sub (Nat.add (center f).p (2^54)) (center f).n
def fee (f : B) :=
  let y := Nat.add (Nat.mul f.e (2^47)) d
  Nat.mul y y

theorem center_eq (f : B) :
    (center f).val = f.val.mid * Radar.S / D := by
  rw [center,Z.val_byNat,Z.val_smul,cast_d]
  rfl

theorem biased_eq (f : B) (h : bounded f = true) :
    (biased f : ℤ) = f.val.mid * Radar.S / D + 2^54 := by
  rw [← center_eq]
  change ((↑((center f).p+2^54-(center f).n : ℕ) : ℤ)) = _
  rw [Int.natCast_sub (show (center f).n ≤ (center f).p+2^54 from Nat.ble_eq.mp h),Int.natCast_add,Z.val]
  omega

theorem fee_eq (f : B) : (fee f : ℤ) = (Roll.error f.val)^2 := by
  change (((f.e*2^47+d)*(f.e*2^47+d) : ℕ) : ℤ) = _
  rw [Int.natCast_mul,Int.natCast_add,Int.natCast_mul,cast_d,pow_two]
  rfl

def sample (T : List ℕ) (a b : Node) (prior pole : ℕ × ℕ) (z x : ℕ) : Stamp :=
  let v := bound T a.degree b.degree z (Nat.add pole.1 pole.2)
  let g := diagonal x v
  let f := variation a b prior x
  ⟨v,g,biased f,fee f,proper x v g && bounded f⟩

def xMat (xs : List ℕ) : Mat := fun i j => Dense.digit 48 (kth xs i) j

noncomputable def sampleAt (xs T : List ℕ) (V : List ℤ) (pol : Bool) (i j : ℕ) :=
  sample T (n i) (m j) (p pol i j) (p true i j) (kth V i).toNat (xMat xs i j)

noncomputable def registry (xs T : List ℕ) (V : List ℤ) (pol : Bool) (i : ℕ) :=
  rowCode (sampleAt xs T V pol i) 91 0

def InputOK (X : Limit.Inputs) (xs : List ℕ) :=
  ∀ i < 166, ∀ j < 91, Limit.atX X i j = (xMat xs i j : ℤ)

theorem input_ok (X : Limit.Inputs) (xs : List ℕ) (hl : xs.length = 166)
    (hx : X = TrackMidpoint.Packed.grid Int.ofNat 91 xs) : InputOK X xs := by
  intro i hi j hj
  have hh : i < xs.length := by rwa [hl]
  rw [Limit.atX,hx,TrackMidpoint.Packed.lookup _ _ _ _ _ hh hj,xMat,kth,
    List.getElem?_eq_getElem hh,Option.getD_some]
  rfl

structure Setup (b : Band) (X : Limit.Inputs) (xs T : List ℕ) (V : List ℤ) (r : ℕ) : Prop where
  input : InputOK X xs
  loss : (r:ℤ) = Limit.loss b.h0
  side : T = tiers r
  faces_eq : V = faces r
  valid : safe V = true

variable {b : Band} {X : Limit.Inputs} {xs T : List ℕ} {V : List ℤ} {r : ℕ}

theorem sample_eq (H : Setup b X xs T V r) (i j : ℕ) (hi : i < 166) (hj : j < 91) :
    Limit.getAt (grid b X) i j =
      ⟨xMat xs i j,(sampleAt xs T V b.pol i j).v,(sampleAt xs T V b.pol i j).d⟩ := by
  have hi' : i < left.size := hi
  have hj' : j < right.size := hj
  have h := face_eq H.loss V H.faces_eq H.valid i hi
  have h₁ := prior_eq true i j hi hj
  simp only [Limit.getAt,grid,ThreeSat.Window.g,Limit.rows,grev _ _ i hi',grev _ _ j hj',
    H.input i hi j hj,readN,readM,h₁,Box.hi,sampleAt,sample]
  have hw : (↑(Nat.add (p true i j).1 (p true i j).2) : ℤ) =
      (p true i j).1+(p true i j).2 := Int.natCast_add .. 
  rw [H.side,diagonal_value,bound_eq H.loss,h,hw]
  rfl

theorem shift_eq (H : Setup b X xs T V r) (i j : ℕ) (hi : i < 166) (hj : j < 91) :
    Phase.cell (shifts (grid b X) b) i j =
      (variation (n i) (m j) (p b.pol i j) (xMat xs i j)).val := by
  have hi' : i < left.size := hi
  have hj' : j < right.size := hj
  change Radar.get (Radar.get (shifts (grid b X) b) i) j = _
  simp only [shifts,ThreeSat.Window.shifts,Roll.shiftArr,grev _ _ i hi',grev _ _ j hj',
    Roll.shift,sample_eq H i j hi hj,readN,readM,prior_eq b.pol i j hi hj,variation_eq]
  rfl

theorem sample_proper (H : Setup b X xs T V r) (i j : ℕ) (hi : i < 166) (hj : j < 91)
    (hv : (sampleAt xs T V b.pol i j).ok = true) :
    Limit.proper (Limit.getAt (grid b X) i j) = true := by
  rw [sample_eq H i j hi hj]
  exact proper_ok _ _ _ (Bool.and_eq_true_iff.mp hv).1

theorem sample_first (H : Setup b X xs T V r) (i j : ℕ) (hi : i < 166) (hj : j < 91)
    (hv : (sampleAt xs T V b.pol i j).ok = true) :
    ((sampleAt xs T V b.pol i j).u : ℤ) =
      Roll.first (shifts (grid b X) b) i j + 2^54 := by
  rw [Roll.first,shift_eq H i j hi hj]
  exact biased_eq _ (Bool.and_eq_true_iff.mp hv).2

theorem sample_fee (H : Setup b X xs T V r) (i j : ℕ) (hi : i < 166) (hj : j < 91) :
    ((sampleAt xs T V b.pol i j).fee : ℤ) =
      (Roll.error (Phase.cell (shifts (grid b X) b) i j))^2 := by
  rw [shift_eq H i j hi hj]
  exact fee_eq _

end TrackReference.Windows
