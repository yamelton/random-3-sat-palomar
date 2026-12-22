module
public import TrackMidpoint.Vector
import all TrackMidpoint.Vector
public import TrackMidpoint.Lanes
import all TrackMidpoint.Lanes
public import TrackBatch.Index
import all TrackBatch.Index
@[expose] public section


/-! The retained matrix uses only prefixes of at most 2600 front rows.
Store each of their two words a second time with eight slots per digit,
so that one multiplication gives the outer product with a group of
eight adjacent coefficients. -/
namespace TrackMidpoint.LowRows
open ThreeSat ThreeSat.Radar TrackBatch Radix TrackPower.Dense
set_option maxHeartbeats 600000
set_option maxRecDepth 8192

structure Row where
  re : Nat
  im : Nat
  wideRe : Nat
  wideIm : Nat
  deriving Inhabited

def scatter (n z : Nat) : Nat :=
  Nat.rec (motive := fun _ => Nat) 0
    (fun i r => Nat.add r (Nat.shiftLeft (digit 128 z i) (Nat.mul 1024 i))) n

theorem scatter_eq (n z : Nat) : scatter n z = forward 1024 n (digit 128 z) := by
  induction n with
  | zero => simp [forward]; rfl
  | succ n ih =>
    change scatter n z + (digit 128 z n <<< (1024*n)) = _
    rw [ih,forward,forward,Finset.sum_range_succ,Nat.shiftLeft_eq,pow_mul]
    rfl

def sentinel := Nat.shiftLeft 1 169984

set_option exponentiation.threshold 170000 in
theorem sentinel_eq : sentinel = (2^1024)^166 := by
  change 1 <<< (1024*166) = _
  rw [Nat.shiftLeft_eq,Nat.one_mul,pow_mul]

def build (p : PackedBeam) : Row :=
  ⟨p.re.word,p.im.word,Nat.add (scatter 166 p.re.word) sentinel,Nat.add (scatter 166 p.im.word) sentinel⟩

def field (A : Chart) (k : Nat) (b : Bool) (i : Nat) :=
  if i < 166 then (Linear.val (coord (beam A k) b) i + 2^47).toNat else 0

structure Valid (A : Chart) (k : Nat) (z : Row) : Prop where
  re : z.re = forward 128 168 (field A k false)
  im : z.im = forward 128 168 (field A k true)
  wideRe : z.wideRe = forward 1024 166 (field A k false) + sentinel
  wideIm : z.wideIm = forward 1024 166 (field A k true) + sentinel
  bound : ∀ b i, i < 168 → field A k b i ≤ 2^48
  value : ∀ b i, i < 166 → (field A k b i:Int) =
      Linear.val (coord (beam A k) b) i + 2^47

def Correct (A : Chart) (M : Nat → Row) :=
  ∀ k < 2600, Valid A k (M k)

theorem padded (A : Chart) (k : Nat) (b : Bool) :
    forward 128 168 (field A k b) = forward 128 166 (field A k b) := by
  rw [show 168 = 166+2 by decide,Lanes.append]
  have h : (fun i => field A k b (166+i)) = fun _ => 0 := by
    funext i
    exact if_neg (by omega)
  rw [h]
  simp [forward]

theorem agrees {A : Chart} {k : Nat} {q : PackedBeam}
    (h : Agreement 166 (beam A k) q) : Valid A k (build q) := by
  have lane (b : Bool) :
      let z := bif b then q.im.word else q.re.word
      z = forward 128 168 (field A k b) ∧ scatter 166 z = forward 1024 166 (field A k b) ∧
      (∀ i < 168, field A k b i ≤ 2^48) ∧
      ∀ i < 166, (field A k b i:Int) = Linear.val (coord (beam A k) b) i + 2^47 := by
    have hr : Represents false 128 166 (2^47) (2^48) (bif b then q.im else q.re)
        (Linear.val (coord (beam A k) b)) := by cases b; exact h.re; exact h.im
    obtain ⟨f,he,hf⟩ := hr
    have hz : (bif b then q.im.word else q.re.word) = forward 128 166 f := by
      have hh := congrArg Data.word he
      cases b <;> exact hh
    have hfield (i : Nat) (hi : i < 166) : field A k b i = f i := by
      have hval : (f i:Int) = Linear.val (coord (beam A k) b) i + 2^47 := by
        simpa using (hf i hi).2
      rw [field,if_pos hi,← hval]
      simp
    dsimp only
    rw [hz,padded,scatter_eq]
    refine ⟨Lanes.congr _ _ (fun i hi => (hfield i hi).symm),?_,?_,?_⟩
    · exact Lanes.congr _ _ fun i hi => by
        rw [Lanes.digit_forward (fun j hj => lt_of_le_of_lt (hf j hj).1 (by decide)) i hi,
          hfield i hi]
    · intro i hi
      by_cases hl : i < 166
      · rw [hfield i hl]; exact (hf i hl).1
      · simp [field,hl]
    · intro i hi
      rw [hfield i hi]
      simpa using (hf i hi).2
  exact ⟨(lane false).1,(lane true).1,congrArg (· + sentinel) (lane false).2.1,
     congrArg (· + sentinel) (lane true).2.1,
     fun b => (lane b).2.2.1,fun b => (lane b).2.2.2⟩

def pick (groups : List (List PackedBeam)) (k : Nat) :=
  ((groups[k/100]?).getD [])[k%100]?

def Present (groups : List (List PackedBeam)) (k : Nat) (z : Row) :=
  (pick groups k).map build = some z

theorem pick_eq {groups : List (List PackedBeam)}
    (h : groups.all (fun g => g.length == 100) = true) (k : Nat) :
    pick groups k = groups.flatten[k]? := by
  induction groups generalizing k with
  | nil => simp [pick]
  | cons g gs ih =>
    rw [List.all_cons,Bool.and_eq_true,beq_iff_eq] at h
    rw [List.flatten_cons]
    by_cases hk : k < 100
    · rw [List.getElem?_append_left (show k < g.length by omega)]
      simp [pick,Nat.div_eq_of_lt hk,Nat.mod_eq_of_lt hk]
    · rw [List.getElem?_append_right (show g.length ≤ k by omega),h.1,← ih h.2]
      simp only [pick,show k/100 = (k-100)/100+1 by omega,
        show k%100 = (k-100)%100 by omega,List.getElem?_cons_succ]

theorem correct {A : Chart} {groups : List (List PackedBeam)} {M : Nat → Row}
    (ha : Representation 166 A groups.flatten) (hs : A.size = 3400)
    (hg : groups.all (fun g => g.length == 100) = true)
    (hm : Index.Segment (Present groups) 0 2600 M) : Correct A M := by
  intro k hk
  have hi : k < groups.flatten.length := by rw [← ha.size,hs]; omega
  have he := Index.atIndex hm k hk
  rw [Present,pick_eq hg,List.getElem?_eq_getElem hi,Option.map_some,Option.some.injEq] at he
  rw [← he]
  exact agrees (ha.get k hi)

#print axioms correct
end TrackMidpoint.LowRows
