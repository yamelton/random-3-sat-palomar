module
public import Mathlib.Algebra.BigOperators.Intervals
public import TrackBatch.WideNorm
import all TrackBatch.WideNorm
@[expose] public section


namespace TrackBatch.Wide
open ThreeSat ThreeSat.Discount ThreeSat.Batch Radix Lanes Slices Columns Finset

set_option exponentiation.threshold 1024
set_option maxHeartbeats 150000
set_option maxRecDepth 8192

private def flip (n : Nat) (f : Nat → Nat) (i : Nat) := f (n-1-i)

private theorem backward_flip (w n : Nat) (f : Nat → Nat) :
    backward w n (flip n f) = forward w n f :=
  sum_range_reflect (fun i => f i * base w ^ i) n

private theorem to_forward (w n : Nat) (f : Nat → Nat) :
    backward w n f = forward w n (flip n f) := by
  rw [← backward_flip]
  exact sum_congr rfl fun i hi => by
    have := mem_range.mp hi
    simp [flip,show n-1-(n-1-i) = i by omega]

private theorem norm_either {w n : Nat} {z : Data} (back : Bool)
    (hw : 96 ≤ w) (hn : n ≤ 4096) (h : normGuard w n z = true) :
    ∃ f : Nat → Nat, z = packed back w n f ∧ (∀ i < n, f i < 2^49) ∧
      (∑ i ∈ range n, absDigit bias (f i)) ≤ limit := by
  obtain ⟨f,hz,hf,hs⟩ := norm_forward hw hn h
  cases back
  · exact ⟨f,hz,hf,hs⟩
  · refine ⟨flip n f,?_,fun i hi => hf _ (by omega),?_⟩
    · rw [hz]
      change Data.mk (forward w n f) (∑ i ∈ range n, f i) =
        Data.mk (backward w n (flip n f)) (∑ i ∈ range n, flip n f i)
      rw [backward_flip]
      exact congrArg (Data.mk _) (sum_range_reflect f n).symm
    · exact le_trans (le_of_eq (sum_range_reflect (fun i => absDigit bias (f i)) n)) hs

private theorem inject {w n : Nat} {f g : Nat → Nat} (back : Bool)
    (hf : ∀ i < n, f i < base w) (hg : ∀ i < n, g i < base w)
    (he : (packed back w n f).word = (packed back w n g).word)
    (i : Nat) (hi : i < n) : f i = g i := by
  cases back
  · change forward w n f = forward w n g at he
    rw [← lane_forward hf i hi,he,lane_forward hg i hi]
  · change backward w n f = backward w n g at he
    rw [to_forward,to_forward] at he
    have a (j : Nat) (hj : j < n) : flip n f j < base w := hf _ (by omega)
    have b (j : Nat) (hj : j < n) : flip n g j < base w := hg _ (by omega)
    have h : flip n f (n-1-i) = flip n g (n-1-i) := by
      rw [← lane_forward a _ (by omega : n-1-i < n),he,lane_forward b _ (by omega)]
    simpa only [flip,show n-1-(n-1-i) = i by omega] using h

private theorem word_add (back : Bool) (w n : Nat) (f : Nat → Nat) :
    (packed back w n f).word + tiles w n big =
      (packed back w n (fun i => f i + big)).word := by
  rw [tiles_eq]
  cases back
  · exact Lanes.add _ _ _ _
  · change backward w n f + _ = backward _ _ _
    rw [to_forward,to_forward,Lanes.add]
    rfl

theorem scalar_words {w n : Nat} {z : Data} {x : Nat → Nat} (back : Bool)
    (hw : 96 ≤ w) (hn : n ≤ 4096) (h : normGuard w n z = true)
    (hx : ∀ i < n, x i < 2^76)
    (he : (packed back w n x).word = z.word + tiles w n big) :
    packed back w n (fun i => x i-big) = z ∧
      (∑ i ∈ range n, absDigit bias (x i-big)) ≤ limit := by
  obtain ⟨f,hz,hf,hs⟩ := norm_either back hw hn h
  rw [hz,word_add] at he
  have hew : 2^76 ≤ base w := Nat.pow_le_pow_right (by decide) (by omega)
  have he' (i : Nat) (hi : i < n) : f i + big < base w :=
    lt_of_lt_of_le (lt_of_le_of_lt (Nat.add_le_add_right (hf i hi).le _)
      (by decide +kernel : 2^49+big < 2^76)) hew
  have hword (i : Nat) (hi : i < n) : x i-big = f i := by
    rw [inject back (fun j hj => lt_of_lt_of_le (hx j hj) hew) he' he i hi,Nat.add_sub_cancel]
  rw [hz]
  exact ⟨packed_ext _ _ _ hword,
    le_trans (le_of_eq (sum_congr rfl fun i hi => by rw [hword i (mem_range.mp hi)])) hs⟩

noncomputable def checkVector (a : Bool) (n : Nat) (zs : List Packets.Pack) (z : Data) :=
  let w := width a
  normGuard w G z &&
    Nat.beq (Packets.stream (!a) w (project n) zs).word (Nat.add z.word (tiles w G big))

structure Issued (a b c : Bool) (m : Nat) (xs : Source) (zs : List Packets.Pack) : Prop where
  ok : Ready a c xs
  hm : m < orders a
  packed : testPacks a b m xs zs = true

theorem issued (a b c : Bool) (m : Nat) (xs : Source) (zs : List Packets.Pack)
    (ok : Ready a c xs) (hm : Nat.ble (m+1) (orders a) = true)
    (h : testPacks a b m xs zs = true) : Issued a b c m xs zs :=
  ⟨ok,Nat.le_of_ble_eq_true hm,h⟩

private theorem validated_stream {α : Type} {back : Bool} {w n : Nat} {xs : List α}
    {f : α → Nat} {z : Data} (d : α) (hw : 96 ≤ w) (hn : n ≤ 4096) (hl : xs.length = n)
    (hu : ∀ x ∈ xs, f x < 2^76)
    (hs : normGuard w n z = true)
    (he : (Packets.stream back w (fun x => Packets.unit (f x)) xs).word =
      z.word + tiles w n big) :
    validate (accumulate back w (fun x => single bias (f x-big)) xs) z = true := by
  let g := fun i : Nat => xs[i]?.getD d
  have idx : xs = (List.range n).map g := list_range _ d _ hl
  have hx (i : Nat) (hi : i < n) : (f ∘ g) i < 2^76 := by
    apply hu
    rw [idx]
    exact List.mem_map.mpr ⟨i,List.mem_range.mpr hi,rfl⟩
  rw [Packets.at_list _ _ _ _ g n idx] at he
  rw [acc_list back w bias (fun x => f x-big) _ g n idx,validate_spec]
  exact scalar_words back hw hn hs hx he

private theorem final_check {a b c : Bool} {m n : Nat} {xs : Source} {zs : List Packets.Pack}
    {z : Data} (hi : Issued a b c m xs zs) (hn : n < orders a)
    (hv : checkVector a n zs z = true) :
    checked a b c m n (original xs) z = true := by
  have hh := hi.ok.indexed
  rw [Indexed,original_eq] at hh
  have hl : xs.flatten.length = G := by simpa only [List.length_map,List.length_range] using hh.length_eq.symm
  have he := testPacks_ok hi.hm hn hi.ok.valid hi.packed
  simp only [checkVector,Bool.and_eq_true,Nat.beq_eq] at hv
  rw [← he] at hv
  have v := validated_stream (xs:=xs.flatten) (n:=G) (back:=!a) (w:=width a) (z:=z)
    (f:=fun rs => pieceAt b c m rs n) [] (by cases a <;> decide) (by decide) hl
    (fun rs hr => pieceAt_bound b hi.hm (hi.ok.valid _ hr) _ hn) hv.1 hv.2
  rw [checked,compute,acc_flatten,original_eq,← acc_map]
  simp only [pieceAt,shifted_slot] at v
  exact v

theorem transmitted (a b c : Bool) (m n : Nat) (xs : Source) (zs : List Packets.Pack)
    (z : Data) (hi : Issued a b c m xs zs) (hn : Nat.ble (n+1) (orders a) = true)
    (hv : checkVector a n zs z = true) : Side a b c m n z :=
  checked_sound a b c m n (original xs) z hi.ok.indexed (Nat.ble_eq_true_of_le hi.hm)
    hn (final_check hi (Nat.le_of_ble_eq_true hn) hv)

#print axioms TrackBatch.Wide.transmitted
end TrackBatch.Wide
