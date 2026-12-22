module
public import TrackBatch.SliceValue
import all TrackBatch.SliceValue
@[expose] public section


/-! A successful slice certificate checks the full l¹ bound and
recovers a packed integer vector in the orientation needed by the two
matrix products. No row or column symmetry is assumed. -/
namespace TrackBatch.Slices
open ThreeSat ThreeSat.Enclosure ThreeSat.Batch ThreeSat.Discount Columns Radix Finset
set_option exponentiation.threshold 1024
set_option maxHeartbeats 300000
set_option maxRecDepth 8192

abbrev Blocks := List (List (List Row))

noncomputable def compute (a b c : Bool) (m n : Nat) (xs : Blocks) :=
  accumulate (!a) (width a)
    (accumulate (!a) (width a) (fun rs => single bias (slot b c m n rs))) xs

def validate (s : Summary) (z : Data) :=
  Nat.beq s.data.word z.word && Nat.beq s.data.total z.total && Nat.ble s.norm limit

noncomputable def checked (a b c : Bool) (m n : Nat) (xs : Blocks) (z : Data) :=
  validate (compute a b c m n xs) z

theorem validate_spec {s : Summary} {z : Data} :
    validate s z = true ↔ s.data = z ∧ s.norm ≤ limit := by
  rcases s with ⟨l,⟨x,y⟩,v⟩
  rcases z with ⟨u,t⟩
  simp [validate,Nat.beq_eq,Nat.ble_eq]

def centered (a b c : Bool) (m n i : Nat) := center (sourceSum a b c m n i)

structure Side (a b c : Bool) (m n : Nat) (z : Data) : Prop where
  fits : ∀ i < G, fit (sourceSum a b c m n i) = true
  norm : (∑ i ∈ range G, |centered a b c m n i|) ≤ 2*S
  data : Represents (!a) (width a) G bias cap z (centered a b c m n)

private theorem flatten_ok {α β : Type} {x : List α} {R : β → α → Prop}
    {v : Nat → β} {count : Nat} {d : α}
    (h : List.Forall₂ R ((List.range count).map v) x) :
    x.length = count ∧ ∀ i < count, R (v i) (x[i]?.getD d) := by
  have hl : x.length = count := by simpa using h.length_eq.symm
  refine ⟨hl, ?_⟩
  intro i hi
  have hu : i < x.length := by rwa [hl]
  have he := h.get (i:=i) (by simpa using hi) hu
  simpa [List.getElem?_eq_getElem hu] using he

private theorem acc_ok {α : Type} {t : α → Nat} {xs : List (List α)}
    {count : Nat} {z : Data} {back : Bool} {w c : Nat} {g : Nat → α}
    (he : xs.flatten = (List.range count).map g)
    (hn : validate (accumulate back w (accumulate back w (fun x => single c (t x))) xs) z = true) :
    packed back w count (t ∘ g) = z ∧
    (∑ i ∈ range count, absDigit c ((t ∘ g) i)) ≤ limit := by
  rw [acc_flatten,acc_list _ _ _ _ _ g count he, validate_spec] at hn
  exact hn

private theorem summary_correct {α β : Type} {xs : List (List α)} {count : Nat}
    {z : Data} {R : β → α → Prop} {v : Nat → β} {t : α → Nat} {back : Bool} {w c : Nat}
    (d : α) (h : List.Forall₂ R ((List.range count).map v) xs.flatten)
    (hn : validate (accumulate back w (accumulate back w (fun x => single c (t x))) xs) z = true) :
    ∃ (g : Nat → α) (f : Nat → Nat),
      (∀ i < count, R (v i) (g i)) ∧
      (∀ i, f i = t (g i)) ∧
      packed back w count f = z ∧
      (∑ i ∈ range count, absDigit c (f i)) ≤ limit := by
  let g := fun i : Nat => xs.flatten[i]?.getD d
  have H := flatten_ok (d:=d) h
  refine ⟨g,t ∘ g,H.2,fun _ => rfl,?_⟩
  exact acc_ok (w:=w) (back:=back) (c:=c) (t:=t) (xs:=xs)
    (list_range _ d _ H.1) hn

private theorem abs_bounds {v : Nat} (h : absDigit bias v ≤ limit) : 0 < v ∧ v ≤ cap := by
  have hb : bias = 281474976710656 := by decide +kernel
  have hl : limit = 70368744177664 := by decide +kernel
  have hc : cap = 562949953421312 := by decide +kernel
  change v-bias + (bias-v) ≤ limit at h
  omega

private theorem signed_abs {x : Int} {v : Nat} (h : (v:Int) = x+bias) :
    (absDigit bias v : Int) = |x| := by
  change ((v-bias+(bias-v) : Nat) : Int) = _
  rw [abs_eq_max_neg]
  omega

theorem checked_sound (a b c : Bool) (m n : Nat) (xs : Blocks) (z : Data)
    (ht : Indexed a xs.flatten)
    (hm : Nat.ble (m+1) (orders a) = true)
    (hn : Nat.ble (n+1) (orders a) = true)
    (h : checked a b c m n xs z = true) : Side a b c m n z := by
  have hm' : m < orders a := Nat.le_of_ble_eq_true hm
  have hn' : n < orders a := Nat.le_of_ble_eq_true hn
  obtain ⟨g,f,hg,hf,hw,hl⟩ := summary_correct (count:=G) (v:=block)
    (R:=List.Forall₂ (Stored a)) (xs:=xs) (t:=slot b c m n) (w:=width a) (back:=!a)
    (c:=bias) (z:=z) [] ht h
  have bound (i : Nat) (hi : i < G) : 0 < f i ∧ f i ≤ cap := by
    refine abs_bounds <| le_trans ?_ hl
    exact single_le_sum (f:=fun i => absDigit bias (f i)) (fun _ _ => Nat.zero_le _)
      (mem_range.mpr hi)
  have he (i : Nat) (hi : i < G) : (f i : Int) = centered a b c m n i + bias := by
    have hp := (bound i hi).1
    rw [hf i] at hp ⊢
    exact pos_slot b c hm' hn' (hg i hi) hp
  refine ⟨fun i hi => block_fit b c hm' hn' i (hg i hi),?_,
    f,hw.symm,fun i hi => ⟨(bound i hi).2, he i hi⟩⟩
  have ht' : (limit:Int) = 2*S := by decide +kernel
  rw [← ht']
  refine le_trans ?_ (Int.ofNat_le.mpr hl)
  push_cast
  exact le_of_eq (sum_congr rfl fun i hi => (signed_abs (he i (mem_range.mp hi))).symm)

#print axioms TrackBatch.Slices.checked_sound

end TrackBatch.Slices
