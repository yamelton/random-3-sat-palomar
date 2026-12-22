module
public import SatRadar
import all SatRadar
@[expose] public section


/-! A streaming version of the Radar decoder. The eight ASCII characters
of a word are consumed from the head, so conversion never performs
random access into a long UTF-8 byte array. -/
namespace TrackMidpoint
open ThreeSat.Radar

noncomputable def ascii : List Char → Bool :=
  List.rec (motive := fun _ => Bool) true (fun c _ ih => Nat.ble c.toNat 127 && ih)

noncomputable def wordsAux : List Char → Nat → Nat → List Nat :=
  List.rec (motive := fun _ => Nat → Nat → List Nat)
    (fun _ _ => [])
    (fun c _ ih k v =>
      let w := Nat.sub (Nat.add (Nat.mul 64 v) c.toNat) 48
      Nat.casesOn k (w :: ih 7 0) (fun j => ih j w))

noncomputable def words (s : String) : List Nat := wordsAux s.toList 7 0

def same (a : ByteArray) (p : Nat) (l : List Char) : Prop :=
  (a.data.toList.drop p).map UInt8.toNat = l.map Char.toNat

theorem same_start {s : String} (h : ascii s.toList = true) : same s.toUTF8 0 s.toList := by
  rw [String.toUTF8_eq_toByteArray, ← String.utf8Encode_toList]
  unfold same List.utf8Encode
  rw [List.toList_data_toByteArray]
  rw [List.drop_zero]
  generalize s.toList = l at *
  induction l with
  | nil => rfl
  | cons c cs ih =>
    change (Nat.ble c.toNat 127 && ascii cs) = true at h
    rw [Bool.and_eq_true,Nat.ble_eq] at h
    have hc : String.utf8EncodeChar c = [UInt8.ofNat c.toNat] := by
      unfold String.utf8EncodeChar
      exact if_pos h.1
    rw [List.flatMap_cons,hc,List.map_append,ih h.2]
    simp only [List.map_cons,List.map_nil,UInt8.toNat_ofNat',Nat.mod_eq_of_lt
      (show c.toNat < 2^8 from by omega)]
    rfl

theorem same_next {a : ByteArray} {p : Nat} {c : Char} {cs : List Char}
    (h : same a p (c::cs)) :
    (a[p]?.getD 48).toNat = c.toNat ∧ same a (p+1) cs := by
  unfold same at *
  constructor
  · have u := congrArg (fun l : List Nat => l[0]?) h
    simp only [List.getElem?_map,List.getElem?_drop,Nat.add_zero,Array.getElem?_toList,
      List.getElem?_cons_zero,Option.map_some] at u
    have q : a[p]? = a.data[p]? := by cases a; rfl
    rw [q]
    cases hx : a.data[p]? <;> simp [hx] at u ⊢
    exact u
  · rw [← List.drop_drop,List.map_drop,h]
    rfl

theorem wordsAux_nil (k v : Nat) : wordsAux [] k v = [] := rfl
theorem wordsAux_zero (c : Char) (cs : List Char) (v : Nat) :
    wordsAux (c::cs) 0 v = (64*v+c.toNat-48) :: wordsAux cs 7 0 := rfl
theorem wordsAux_succ (c : Char) (cs : List Char) (k v : Nat) :
    wordsAux (c::cs) (k+1) v = wordsAux cs k (64*v+c.toNat-48) := rfl

theorem wordsAux_length (l : List Char) (k v : Nat) :
    (wordsAux l k v).length = (l.length+7-k)/8 := by
  induction l generalizing k v with
  | nil => simp only [wordsAux_nil,List.length_nil]; omega
  | cons c cs ih =>
    cases k with
    | zero => rw [wordsAux_zero,List.length_cons,ih,List.length_cons]; omega
    | succ k => rw [wordsAux_succ,ih,List.length_cons]; omega

theorem words_length {s : String} (h : ascii s.toList = true) :
    (words s).length = s.toUTF8.size/8 := by
  have hh := congrArg List.length (same_start h)
  simp only [List.length_map,List.drop_zero,Array.length_toList] at hh
  rw [words,wordsAux_length,← hh,Nat.add_sub_cancel]
  rfl

theorem wordsAux_get {a : ByteArray} {p : Nat} {l : List Char}
    (hs : same a p l) (k v i : Nat) (hi : i < (wordsAux l k v).length) :
    (wordsAux l k v)[i]? = some
      (if i = 0 then takeBits a p (k+1) v else takeBits a (p+(k+1)+8*(i-1)) 8 0) := by
  induction l generalizing p k v i with
  | nil => rw [wordsAux_nil,List.length_nil] at hi; omega
  | cons c cs ih =>
    obtain ⟨hc,hs'⟩ := same_next hs
    cases k with
    | zero =>
      rw [wordsAux_zero] at hi ⊢
      cases i with
      | zero => simp [takeBits,hc]
      | succ i =>
        rw [List.getElem?_cons_succ, if_neg (Nat.succ_ne_zero _),Nat.add_sub_cancel]
        have hr := ih hs' 7 0 i (Nat.lt_of_succ_lt_succ hi)
        rw [hr]
        split
        · rename_i h; subst i; rfl
        · congr 2; omega
    | succ k =>
      rw [wordsAux_succ] at hi ⊢
      rw [ih hs' k _ i hi]
      split
      · rw [← hc]; rfl
      · congr 2; omega

theorem words_get {s : String} (h : ascii s.toList = true) (i : Nat)
    (hi : i < (words s).length) :
    (words s)[i]? = some (takeBits s.toUTF8 (8*i) 8 0) := by
  rw [words, wordsAux_get (same_start h) 7 0 i hi]
  split
  · rename_i h0; subst i; rfl
  · congr 2; omega

end TrackMidpoint
