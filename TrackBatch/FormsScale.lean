module
public import TrackBatch.FormsFold
import all TrackBatch.FormsFold
public import TrackMidpoint.Vector
import all TrackMidpoint.Vector
@[expose] public section


/-! Simultaneous scaling of all columns of one parity. Both the beam and
the product with the radius are biased, so the kernel uses only natural
addition, subtraction, multiplication and fixed-width extraction. -/
namespace TrackBatch.Forms.Scale
open ThreeSat Packet Radar Cascade TrackPower Radix Lanes Finset TrackMidpoint

set_option maxHeartbeats 150000
set_option maxRecDepth 8192

def X : Nat := 140737488355328
def Y : Nat := 5070602400912917605986812821504
def L : Nat := 144115188075855872
def C : Nat := 158456325028528675187087900672

def left (a : PackedBeam) (j : Nat) :=
  bif Nat.beq (Nat.mod j 2) 0 then lane 128 a.re.word (Nat.div j 2)
  else Nat.sub 281474976710656 (lane 128 a.im.word (Nat.div j 2))

def scaled (a r : Nat) := Nat.sub (Nat.add Y (Nat.mul a r)) (Nat.mul X r)

def plus (a z : Nat) := Nat.add (Nat.mul a z) (Nat.add (Nat.mul X Y) (Nat.mul L C))

def minus (a z : Nat) := Nat.add (Nat.mul X z) (Nat.mul a Y)

def num (a z : Nat) := Nat.sub (plus a z) (minus a z)

def parallel (a z : Nat) :=
  let p := Nat.add (Nat.mul a z) (tiles 160 91 (Nat.add (Nat.mul X Y) (Nat.mul L C)))
  let q := Nat.add (Nat.mul X z) (tiles 160 91 (Nat.mul a Y))
  pick 160 91 97 63 (Nat.sub p q)

variable {p : Beam} {a : PackedBeam}

theorem part_agrees {w : Data} {f : Nat → Int}
    (h : Represents false 128 91 (2^47) (2^48) w f) {j : Nat} (hj : j < 91) :
    lane 128 w.word j ≤ 2^48 ∧ (lane 128 w.word j:Int) = f j + X := by
  obtain ⟨g,rfl,hg⟩ := h
  change lane 128 (forward 128 91 g) j ≤ 2^48 ∧
    (lane 128 (forward 128 91 g) j:Int) = f j+X
  rw [lane_forward (fun i hi => lt_of_le_of_lt (hg i hi).1 (by decide)) _ hj]
  exact hg j hj

theorem left_agrees (h : Agreement 91 p a) {j : Nat} (hj : j < 182) :
    left a j ≤ 2^48 ∧ (left a j:Int) = Cascade.signed p j + X := by
  have hk : j/2 < 91 := by omega
  by_cases he : j%2 = 0
  · have hb : Nat.beq (Nat.mod j 2) 0 = true := by rw [Nat.beq_eq]; exact he
    rw [left,hb,cond_true,Cascade.signed,if_pos he]
    exact part_agrees h.re hk
  · have hb : Nat.beq (Nat.mod j 2) 0 = false := Bool.eq_false_iff.mpr (fun ht => he (by rw [Nat.beq_eq] at ht;exact ht))
    rw [left,hb,cond_false,Cascade.signed,if_neg he]
    have ht := part_agrees h.im hk
    change 281474976710656 - lane 128 a.im.word (j/2) ≤ 2^48 ∧
      ((281474976710656 - lane 128 a.im.word (j/2):Nat):Int) = _
    unfold X at *
    omega

variable {u v r z : Nat}

theorem scaled_bound (hu : u ≤ 2^48) (hr : r ≤ 2^54) : scaled u r ≤ 2^104 := by
  have hx := Nat.mul_le_mul hu hr
  change Y + u*r - X*r ≤ _
  unfold Y X
  omega

theorem scaled_eq (u : Nat) (hr : r ≤ 2^54) :
    (scaled u r:Int) = ((u:Int)-X)*r+Y := by
  have hx : X*r ≤ Y := Nat.le_trans (Nat.mul_le_mul_left X hr) (by decide +kernel)
  change ((Y+u*r-X*r:Nat):Int) = _
  rw [Int.ofNat_sub (by omega)]
  push_cast
  ring

theorem num_bounds (hu : u ≤ 2^48) (hz : z ≤ 2^104) :
    minus u z ≤ plus u z ∧ num u z < base 160 := by
  have ha := Nat.mul_le_mul hu hz
  have hb := Nat.mul_le_mul_left X hz
  have hc := Nat.mul_le_mul_right Y hu
  change X*z + u*Y ≤ u*z + (X*Y+L*C) ∧
    u*z + (X*Y+L*C) - (X*z + u*Y) < 2^160
  unfold X Y L C at *
  omega

theorem value_eq (hu : u ≤ 2^48) (hv : v ≤ 2^48) (hr : r ≤ 2^54) :
    ((((num u (scaled v r)) >>> 97) &&& (2^63-1) : Nat) : Int) =
      ((u:Int)-X)*((v:Int)-X)*r / cut + L := by
  have hn := num_bounds hu (scaled_bound hv hr)
  have he : (num u (scaled v r):Int) = ((u:Int)-X)*((v:Int)-X)*r + L*C := by
    change ((plus u (scaled v r)-minus u (scaled v r):Nat):Int) = _
    rw [Int.ofNat_sub hn.1]
    change ((u*scaled v r+(X*Y+L*C):Nat):Int) - ((X*scaled v r+u*Y:Nat):Int) = _
    push_cast
    rw [scaled_eq _ hr]
    ring
  have hb : num u (scaled v r)/2^97 < 2^63 := by
    rw [Nat.div_lt_iff_lt_mul (by decide)]
    exact hn.2
  rw [Nat.and_two_pow_sub_one_eq_mod,Nat.shiftRight_eq_div_pow,Nat.mod_eq_of_lt hb,
    Int.natCast_ediv,he]
  change (((u:Int)-X)*((v:Int)-X)*r+(L:Int)*cut)/cut = _
  rw [Int.add_mul_ediv_right _ _ (by decide +kernel)]

theorem parallel_eq {f : Nat → Nat} (hu : u ≤ 2^48) (hf : ∀ i < 91, f i ≤ 2^104) :
    parallel u (forward 160 91 f) = forward 160 91
      (fun i => (num u (f i) >>> 97) &&& (2^63-1)) := by
  change pick 160 91 97 63 ((u*forward 160 91 f + tiles 160 91 (X*Y+L*C)) -
    (X*forward 160 91 f + tiles 160 91 (u*Y))) = _
  rw [tiles_eq,tiles_eq,Lanes.mul,Lanes.mul,Lanes.add,Lanes.add]
  change pick 160 91 97 63 (forward 160 91 (fun i => plus u (f i)) - forward 160 91 (fun i => minus u (f i))) = _
  rw [Lanes.sub _ _ _ _ (fun i hi => (num_bounds hu (hf i hi)).1)]
  exact pick_eq (by decide) (fun i hi => (num_bounds hu (hf i hi)).2)

#print axioms TrackBatch.Forms.Scale.value_eq
end TrackBatch.Forms.Scale
