module
public import TrackBatch.FormsScale
import all TrackBatch.FormsScale
public import TrackBatch.Reblock
import all TrackBatch.Reblock
@[expose] public section


/-! Replay the two parity halves of each sheet against the original
beam and radius. A masked equality also checks the 43-bit bound used by
the weighted accumulation. -/
namespace TrackBatch.Forms.Scale
open ThreeSat Packet Radar Cascade TrackPower Radix Lanes Finset TrackMidpoint Reblock

set_option maxHeartbeats 150000
set_option maxRecDepth 8192

def rightAt (r : Nat → Nat) (a : PackedBeam) (q k : Nat) :=
  scaled (left a (Nat.add (Nat.mul 2 k) q)) (r k)

def rightWord (r : Nat → Nat) (a : PackedBeam) (q : Nat) :=
  (chunks false 160 (rightAt r a q) 7 91 0).word

def half (q z : Nat) := pick 160 91 (Nat.mul 80 q) 80 z

def rowCheck (r : Nat → Nat) (a : PackedBeam) (w i q : Nat) :=
  let t := Reblock.part 80 (Nat.mul 182 i) 182 w
  Nat.beq (Nat.add (half q t) (tiles 160 91 (Nat.sub L bias)))
    (parallel (left a i) (rightWord r a q))

def allCheck (r : Nat → Nat) (a : PackedBeam) (w n : Nat) :=
  Nat.rec (motive:=fun _ => Bool) true (fun i z =>
    rowCheck r a w i 0 && rowCheck r a w i 1 && z) n

def check (r : Nat → Nat) (a : PackedBeam) (w : Nat) :=
  Nat.beq (pick 80 1820 0 43 w) w && allCheck r a w 10

structure Radii (v : Linear.Big) (r : Nat → Nat) : Prop where
  bound : ∀ j < 91, r j ≤ 2^54
  eq : ∀ j < 91, Linear.val v j = (r j:Int)

structure Agree (p : Beam) (v : Linear.Big) (w : Nat) : Prop where
  basis : w = forward 80 1820 (lane 80 w)
  size : ∀ j < 1820, lane 80 w j ≤ bias*2
  eq : ∀ i < 10, ∀ j < 182, (lane 80 w (182*i+j):Int) =
    Cascade.signed p i * Cascade.signed p j * Linear.val v (j/2) / cut + bias

variable {p : Beam} {r : Nat → Nat} {a : PackedBeam} {v : Linear.Big} {i j q k w n : Nat}

theorem right_eq (r : Nat → Nat) (a : PackedBeam) (q : Nat) :
    rightWord r a q = forward 160 91 (rightAt r a q) := by
  rw [rightWord,chunks_eq _ _ _ _ _ _ (by decide)]
  simp only [Nat.zero_add]
  rfl

theorem mask (hw : pick 80 1820 0 43 w = w) :
    w = forward 80 1820 (lane 80 w) ∧ ∀ j < 1820, lane 80 w j ≤ bias*2 := by
  have ht : tiles 80 1820 (2^43-1) < Radix.base 80 ^ 1820 := by
    rw [tiles_eq]
    exact forward_lt fun _ _ => by decide
  have hn : w < Radix.base 80 ^ 1820 := by
    rw [← hw]
    exact lt_of_le_of_lt Nat.and_le_right ht
  have he := rebuild hn
  refine ⟨he,?_⟩
  have hs := pick_eq (w:=80) (n:=1820) (t:=0) (len:=43) (f:=lane 80 w) (by decide)
    (fun j _ => lane_lt _ _ _)
  rw [← he,hw] at hs
  intro j hj
  have hu := congrArg (fun z => lane 80 z j) hs
  have hb (j : Nat) (_h : j < 1820) : (lane 80 w j >>> 0) &&& (2^43-1) < Radix.base 80 :=
    lt_of_le_of_lt Nat.and_le_right (by decide)
  change lane 80 w j = lane 80 (forward _ _ _) j at hu
  rw [lane_forward hb j hj] at hu
  exact le_trans hu.le (le_trans Nat.and_le_right (by decide))

theorem allCheck_eq (h : allCheck r a w n = true) (hi : i < n) (hq : q < 2) :
    rowCheck r a w i q = true := by
  induction n with
  | zero => omega
  | succ n ih =>
    change (rowCheck r a w n 0 && rowCheck r a w n 1 && allCheck r a w n) = true at h
    rw [Bool.and_eq_true,Bool.and_eq_true] at h
    rcases Nat.lt_or_eq_of_le (Nat.le_of_lt_succ hi) with hi|rfl
    · exact ih h.2 hi
    · rcases (show q = 0 ∨ q = 1 by omega) with rfl|rfl
      · exact h.1.1
      · exact h.1.2

theorem half_eq (hw : w = forward 80 1820 (lane 80 w)) (hi : i < 10) (hq : q < 2) :
    half q (Reblock.part 80 (182*i) 182 w) =
      forward 160 91 (fun k => lane 80 w (182*i+(2*k+q))) := by
  have he := part_eq (w:=80) (m:=1820) (i:=182*i) (n:=182) (f:=lane 80 w) (by omega)
    (fun j _ => lane_lt _ _ _)
  rw [← hw] at he
  rw [he]
  obtain ⟨ha,hb⟩ := even_odd (w:=80) (n:=91) (f:=fun j => lane 80 w (182*i+j))
    (fun _ _ => lane_lt _ _ _)
  rcases (show q = 0 ∨ q = 1 by omega) with rfl|rfl
  · exact ha
  · exact hb

theorem checked_half (hv : Radii v r) (ha : Agreement 91 p a)
    (hw : w = forward 80 1820 (lane 80 w)) (hb : ∀ j < 1820, lane 80 w j ≤ bias*2)
    (hi : i < 10) (hq : q < 2) (hk : k < 91) (h : rowCheck r a w i q = true) :
    (lane 80 w (182*i+(2*k+q)):Int) =
      Cascade.signed p i * Cascade.signed p (2*k+q) * Linear.val v k / cut + bias := by
  have hu := left_agrees ha (show i < 182 by omega)
  have hj := left_agrees ha (show 2*k+q < 182 by omega)
  have hr (m : Nat) (hm : m < 91) : rightAt r a q m ≤ 2^104 :=
    scaled_bound (left_agrees ha (show 2*m+q < 182 by omega)).1 (hv.bound m hm)
  rw [rowCheck,Nat.beq_eq] at h
  change half q (Reblock.part 80 (182*i) 182 w) + tiles 160 91 (L-bias) =
      parallel (left a i) (rightWord r a q) at h
  rw [half_eq hw hi hq,tiles_eq,Lanes.add,right_eq,parallel_eq hu.1 hr] at h
  have hx (m : Nat) (hm : m < 91) : lane 80 w (182*i+(2*m+q)) + (L-bias) < Radix.base 160 :=
    lt_of_le_of_lt (Nat.add_le_add_right (hb _ (by omega)) _) (by decide +kernel)
  have hy (m : Nat) (_hm : m < 91) : (num (left a i) (rightAt r a q m) >>> 97) &&& (2^63-1) <
      Radix.base 160 := lt_of_le_of_lt Nat.and_le_right (by decide)
  have he := congrArg (fun z => lane 160 z k) h
  change lane 160 (forward _ _ _) k = lane 160 (forward _ _ _) k at he
  rw [lane_forward hx k hk,lane_forward hy k hk] at he
  have he' := congrArg Int.ofNat he
  have hl := value_eq hu.1 hj.1 (hv.bound k hk)
  change ((lane 80 w (182*i+(2*k+q))+(L-bias):Nat):Int) =
    (((num (left a i) (scaled (left a (2*k+q)) (r k)) >>> 97) &&& (2^63-1):Nat):Int) at he'
  rw [Int.natCast_add,Int.ofNat_sub (by decide : bias ≤ L),hl,hu.2,hj.2,add_sub_cancel_right,
    add_sub_cancel_right,← hv.eq k hk] at he'
  omega

theorem check_sound (hv : Radii v r) (ha : Agreement 91 p a) (h : check r a w = true) :
    Agree p v w := by
  rw [check,Bool.and_eq_true,Nat.beq_eq] at h
  obtain ⟨hw,hb⟩ := mask h.1
  refine ⟨hw,hb,?_⟩
  intro i hi j hj
  have he := checked_half hv ha hw hb hi (show j%2 < 2 by omega) (show j/2 < 91 by omega)
    (allCheck_eq h.2 hi (by omega))
  rw [show 2*(j/2)+j%2 = j by omega] at he
  exact he

#print axioms TrackBatch.Forms.Scale.check_sound
end TrackBatch.Forms.Scale
