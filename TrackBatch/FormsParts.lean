module
public import TrackBatch.FormsSheet
import all TrackBatch.FormsSheet
@[expose] public section


/-! Partition the initial segment of the rear beams into small blocks,
retaining the original addresses of the price columns. -/
namespace TrackBatch.Forms.Scale
open ThreeSat Packet Radar Cascade TrackPower Radix Lanes Finset TrackMidpoint

set_option maxHeartbeats 150000
set_option maxRecDepth 8192

noncomputable def testCells (r : Nat → Nat) (ys : List Cell) :=
  List.rec (motive:=fun _ => Nat → List PackedBeam → Bool)
    (fun _ _ => true)
    (fun t _ tail i bs => List.casesOn bs false fun a xs =>
      Nat.beq t.1 i && check r a t.2 && tail (Nat.add i 1) xs) ys

structure Segment (r : Nat → Nat) (i n : Nat) (bs : List PackedBeam) (ys : List Cell) : Prop where
  count : ys.length = n
  len : n ≤ bs.length
  pass : ∀ j (hj : j < n), (ys[j]'(by omega)).1 = i+j ∧
    check r (bs[j]'(by omega)) (ys[j]'(by omega)).2 = true

def Groups (r : Nat → Nat) (i n : Nat) (bs : List (List PackedBeam)) (xs : Parts) :=
  Segment r i n bs.flatten xs.flatten

variable {r : Nat → Nat} {i n : Nat} {bs : List PackedBeam} {ys : List Cell}

theorem test_sound (h : testCells r ys i bs = true) : Segment r i ys.length bs ys := by
  induction ys generalizing bs i with
  | nil => exact ⟨rfl,Nat.zero_le _,fun j hj => by simp at hj⟩
  | cons y ys ih =>
    cases bs with
    | nil => exact False.elim (Bool.false_ne_true h)
    | cons b bs =>
      change (Nat.beq y.1 i && check r b y.2 && testCells r ys (i+1) bs) = true at h
      rw [Bool.and_eq_true,Bool.and_eq_true,Nat.beq_eq] at h
      have ht := ih h.2
      refine ⟨rfl,Nat.succ_le_succ ht.len,?_⟩
      intro j hj
      cases j with
      | zero => exact h.1
      | succ j =>
        have he := ht.pass j (Nat.lt_of_succ_lt_succ hj)
        rw [show i+1+j = i+j.succ by omega] at he
        exact he

theorem checked (r : Nat → Nat) (i n : Nat) (bs : List PackedBeam) (ys : List Cell)
    (hl : ys.length = n) (h : testCells r ys i bs = true) : Segment r i n bs ys := by
  subst n
  exact test_sound h

theorem last (r : Nat → Nat) (i n : Nat) (bs : List PackedBeam) (ys : List Cell)
    (tt : List (List PackedBeam)) (h : Segment r i n bs ys) : Groups r i n (bs::tt) [ys] := by
  simp only [Groups,List.flatten_cons,List.flatten_nil,List.append_nil]
  refine ⟨h.count,by rw [List.length_append];exact le_trans h.len (Nat.le_add_right _ _),?_⟩
  intro j hj
  rw [List.getElem_append_left (lt_of_lt_of_le hj h.len)]
  exact h.pass j hj

theorem step (r : Nat → Nat) (i n m : Nat) (bs : List PackedBeam) (ys : List Cell)
    (tt : List (List PackedBeam)) (xx : Parts) (h : Segment r i n bs ys)
    (hl : bs.length = n) (k : Groups r (i+n) m tt xx) :
    Groups r i (n+m) (bs::tt) (ys::xx) := by
  unfold Groups at k ⊢
  rw [List.flatten_cons,List.flatten_cons]
  refine ⟨by rw [List.length_append,h.count,k.count],
    by rw [List.length_append,hl]; exact Nat.add_le_add_left k.len _,?_⟩
  intro j hj
  by_cases hu : j < n
  · rw [List.getElem_append_left (by rwa [h.count]),List.getElem_append_left (by rwa [hl])]
    exact h.pass j hu
  · rw [List.getElem_append_right (by rw [h.count];omega),List.getElem_append_right (by rw [hl];omega)]
    have he := k.pass (j-n) (by omega)
    rw [show i+n+(j-n) = i+j by omega] at he
    simpa only [hl,h.count] using he

def fields (xs : Parts) (l : Nat) := lane 80 (xs.flatten.getD l (0,0)).2

theorem packed {B : Chart} {v : Linear.Big} {ys : List PackedBeam} {xs : Parts}
    (hv : Radii v r) (hb : Representation 91 B ys) (h : Segment r 0 n ys xs.flatten) :
    Packed B v n xs (fields xs) := by
  have atCell (l : Nat) (hl : l < n) :
      let c := xs.flatten.getD l (0,0)
      c.1 = l ∧ Agree (beam B l) v c.2 := by
    rw [List.getD_eq_getElem?_getD,List.getElem?_eq_getElem (by rwa [h.count])]
    have he := h.pass l hl
    rw [zero_add] at he
    exact ⟨he.1,check_sound hv (hb.get l (lt_of_lt_of_le hl h.len)) he.2⟩
  constructor
  · apply List.ext_getElem
    · rw [List.length_map,List.length_range,h.count]
    intro i hi hu
    have hi' : i < n := by rwa [h.count] at hi
    have he := atCell i hi'
    simp only [List.getD_eq_getElem?_getD,List.getElem?_eq_getElem hi,Option.getD_some] at he
    rw [List.getElem_map,List.getElem_range]
    apply Prod.ext
    · exact he.1
    · simp only [fields,List.getD_eq_getElem?_getD,List.getElem?_eq_getElem hi,Option.getD_some]
      exact he.2.basis
  · exact fun l hl j hj => (atCell l hl).2.size j hj
  · exact fun l hl i hi j hj => (atCell l hl).2.eq i hi j hj

#print axioms TrackBatch.Forms.Scale.packed
end TrackBatch.Forms.Scale
