module
public import TrackMidpoint.GramFast
import all TrackMidpoint.GramFast
@[expose] public section


/-! Resolve the static part of each triangular comparison once. The
kernel checks this equality independently of the current row. -/
namespace TrackMidpoint.GramPrefix
open TrackBatch Radix Gram
open TrackPower.Dense (lane)
set_option maxHeartbeats 250000
set_option maxRecDepth 8192

abbrev Step := Nat → Nat → Nat → Bool

def step (W : Nat → Nat) (n : Nat) (e : Int) (p : Plan) (j : Nat) : Step :=
  let k := Nat.add j 1
  let y := right n k (back p j)
  fun offset w u =>
    let x := left k ⟨u,0⟩
    sideTest (TrackPower.Dense.digit 64 w j)
      (Nat.land (Nat.shiftRight (W j) offset) 18446744073709551615)
      (Nat.land (Nat.shiftRight u (Nat.mul 96 j)) 2147483647) (digit p j j)
      (pos 96 k bias bias x y) (neg bias bias x y) e.toNat

def scalar (a b mask v c d z t e : Nat) : Step :=
  fun offset w u =>
    let l := Nat.land u mask
    let x := Nat.land (Nat.shiftRight w a) 18446744073709551615
    let y := Nat.land (Nat.shiftRight z offset) 18446744073709551615
    let r := Nat.land (Nat.shiftRight u b) 2147483647
    let P := Nat.add (Nat.land (Nat.shiftRight (Nat.mul l v) b) 79228162514264337593543950335) c
    let Q := Nat.add d (Nat.mul 1073741824 (Nat.mod l 79228162514264337593543950335))
    sideTest x y r t P Q e

def beginAt : Step := fun _ _ _ => true

def join (q r : Step) : Step :=
  fun offset w u => q offset w u && r offset w u

def Exact (W : Nat → Nat) (n : Nat) (e : Int) (p : Plan) (m : Nat) (q : Step) :=
  ∀ i, m ≤ i → q (Nat.mul 64 i) (W i) (p i).word =
    allBelow (test (lane W) n e p i) m

theorem initial (W : Nat → Nat) (n : Nat) (e : Int) (p : Plan) :
    Exact W n e p 0 beginAt := by
  intro i _
  rfl

theorem successor (W : Nat → Nat) (n : Nat) (e : Int) (p : Plan) (j : Nat) (q r : Step)
    (hq : Exact W n e p j q) (hr : r = step W n e p j) :
    Exact W n e p (j+1) (join q r) := by
  intro i hi
  rw [hr,join,hq i (by omega)]
  have he : step W n e p j (Nat.mul 64 i) (W i) (p i).word = test (lane W) n e p i j := by
    have hu : digit p i j = Nat.land (Nat.shiftRight (p i).word (Nat.mul 96 j)) 2147483647 := by
      rw [digit,Nat.ble_eq_true_of_le (by omega),cond_true]
    rw [test,hu]
    rfl
  rw [he]
  rfl

def check (W : Nat → Nat) (n : Nat) (s e : Int) (p : Plan) (i : Nat) (q : Step) :=
  quick n p i && q (Nat.mul 64 i) (W i) (p i).word && diagonal (lane W) n s e p i

theorem checked (W : Nat → Nat) (n : Nat) (s e : Int) (p : Plan) (i : Nat) (q : Step)
    (hn : Nat.ble n 1024 = true) (he : Exact W n e p i q) (h : check W n s e p i q = true) :
    row (lane W) n s e p i = true := by
  rw [check,he i le_rfl] at h
  simp only [row,Bool.and_eq_true] at h ⊢
  exact ⟨⟨quick_sound (Nat.le_of_ble_eq_true hn) h.1.1,h.1.2⟩,h.2⟩

#print axioms checked
end TrackMidpoint.GramPrefix
