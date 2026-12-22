module
public import TrackBatch.Packets
import all TrackBatch.Packets
@[expose] public section


/-! Address widened point columns by blocks and certify four-row packets. -/
namespace TrackBatch.Wide
open ThreeSat ThreeSat.Enclosure ThreeSat.Batch ThreeSat.Discount Radix Lanes
open Columns Slices

set_option exponentiation.threshold 1024
set_option maxHeartbeats 150000
set_option maxRecDepth 8192

abbrev Source := List (List (List Ext))

def original (x : Source) : Blocks := x.map (List.map (List.map Ext.r))

def Valid (a c : Bool) (x : List Ext) :=
  ∃ ps : List Weights.Key, ps.length ≤ 360 ∧ List.Forall₂ (Good a c) ps x

structure Ready (a c : Bool) (x : Source) : Prop where
  indexed : Indexed a (original x).flatten
  valid : ∀ y ∈ x.flatten, Valid a c y

def testExpand (a c : Bool) (e : Ext) := Nat.beq (expanded a c e.r) e.y
def testGrid (a c : Bool) (x : Source) := x.all fun ys => ys.all (fun es => es.all (testExpand a c))

theorem original_eq (x : Source) : (original x).flatten = x.flatten.map (List.map Ext.r) := by
  simp [original,List.map_flatten]

private theorem valid_of {a c : Bool} {ps : List Weights.Key} {es : List Ext}
    (hs : List.Forall₂ (Stored a) ps (es.map Ext.r)) (he : es.all (testExpand a c) = true) :
    List.Forall₂ (Good a c) ps es := by
  induction es generalizing ps with
  | nil => cases hs; exact .nil
  | cons e es ih =>
    rw [List.all_cons,Bool.and_eq_true] at he
    rw [List.map_cons] at hs
    cases hs with
    | cons h ht =>
      refine .cons ⟨h,?_⟩ (ih ht he.2)
      symm
      simpa only [testExpand,Nat.beq_eq,expanded_eq] using he.1

private theorem from_keys {a c : Bool} {ks : List (List Weights.Key)} {es : List (List Ext)}
    (hs : List.Forall₂ (List.Forall₂ (Stored a)) ks (es.map (List.map Ext.r)))
    (hl : ∀ ps ∈ ks, ps.length ≤ 360)
    (he : ∀ rs ∈ es, rs.all (testExpand a c) = true) :
    ∀ rs ∈ es, Valid a c rs := by
  induction es generalizing ks with
  | nil => simp
  | cons e es ih =>
    rw [List.map_cons] at hs
    cases hs with
    | @cons ps _ ks _ h ht =>
      intro rs hr
      rcases List.mem_cons.mp hr with rfl|hr
      · exact ⟨ps,hl _ (List.mem_cons_self ..), valid_of h (he _ (List.mem_cons_self ..))⟩
      · exact ih ht (fun x hx => hl _ (List.mem_cons_of_mem _ hx))
          (fun x hx => he _ (List.mem_cons_of_mem _ hx)) _ hr

theorem ready (a c : Bool) (x : Source) (t : List (List Row)) (ht : Indexed a t)
    (hd : t = (original x).flatten) (he : testGrid a c x = true) : Ready a c x := by
  rw [hd] at ht
  refine ⟨ht,?_⟩
  rw [Indexed,original_eq] at ht
  apply from_keys ht
  · intro ps hp
    obtain ⟨i,_,rfl⟩ := List.mem_map.mp hp
    unfold block
    split <;> simp
  · intro rs hr
    obtain ⟨ys,hy,hr⟩ := List.mem_flatten.mp hr
    exact List.all_eq_true.mp (List.all_eq_true.mp he _ hy) _ hr

noncomputable def pieceAt (b c : Bool) (m : Nat) (rs : List Ext) (n : Nat) :=
  shifted (pieceSum b c m n (rs.map Ext.r)) rs.length

theorem pieceAt_bound {a c : Bool} (b : Bool) {m : Nat} (hm : m < orders a)
    {rs : List Ext} (hv : Valid a c rs) (n : Nat) (hn : n < orders a) :
    pieceAt b c m rs n < 2^76 := by
  obtain ⟨ps,hl,h⟩ := hv
  exact shifted_bound (h.length_eq ▸ hl) (sum_bound b hm hn h)

theorem allSlots_good {a c : Bool} (b : Bool) {m : Nat} (hm : m < orders a)
    {rs : List Ext} (hv : Valid a c rs) :
    allSlots (orders a) b m rs = forward W (orders a) (pieceAt b c m rs) := by
  obtain ⟨ps,hl,h⟩ := hv
  have hz : rs.length ≤ 360 := h.length_eq ▸ hl
  rw [allSlots,pieceWords_eq b hm h,centerWords_eq _ _ _ hz (fun _ hn => sum_bound b hm hn h)]
  rfl

noncomputable def bundle (a b : Bool) (m : Nat) (ys : List (List Ext)) :=
  Packets.stream (!a) (width a) (fun rs => Packets.unit (allSlots (orders a) b m rs)) ys

noncomputable def testPack (a b : Bool) (m : Nat) (ys : List (List Ext)) (z : Packets.Pack) :=
  Nat.ble ys.length 4 && Nat.beq ys.length z.len && Nat.beq (bundle a b m ys).word z.word

noncomputable def testPacks (a b : Bool) (m : Nat) (xs : Source) (zs : List Packets.Pack) :=
  Nat.beq xs.length zs.length && (xs.zip zs).all (fun p => testPack a b m p.1 p.2)

def project (n : Nat) (z : Packets.Pack) : Packets.Pack := ⟨z.len,lane W z.word n⟩

noncomputable def sample (b c : Bool) (m n : Nat) (rs : List Ext) :=
  Packets.unit (pieceAt b c m rs n)

private theorem testPack_ok {a b c : Bool} {m n : Nat} (hm : m < orders a) (hn : n < orders a)
    {ys : List (List Ext)} {z : Packets.Pack} (hv : ∀ x ∈ ys, Valid a c x)
    (h : testPack a b m ys z = true) :
    Packets.stream (!a) (width a) (sample b c m n) ys = project n z := by
  have he : bundle a b m ys = Packets.stream (!a) (width a)
      (fun x => Packets.unit (forward W (orders a) (pieceAt b c m x))) ys := by
    unfold bundle
    apply Packets.equal
    clear h
    induction ys with
    | nil => exact .nil
    | cons y ys ih =>
      exact .cons (congrArg Packets.unit (allSlots_good b hm (hv _ (List.mem_cons_self ..))))
        (ih fun _ hy => hv _ (List.mem_cons_of_mem _ hy))
  simp only [testPack,Nat.ble_eq,Nat.beq_eq,Bool.and_eq_true] at h
  have hw : width a * ys.length ≤ W := by
    refine le_trans (Nat.mul_le_mul_left _ h.1.1) ?_
    cases a <;> decide
  have hf (x : List Ext) (hx : x ∈ ys) (i : Nat) (hi : i < orders a) :
      pieceAt b c m x i < base (width a) :=
    lt_trans (pieceAt_bound b hm (hv x hx) _ hi) (by cases a <;> decide +kernel)
  rw [project,← h.2,he,Packets.project (!a) (pieceAt b c m) ys hw hf n hn]
  unfold sample
  rw [← h.1.2,← Packets.length (!a) (width a) (fun x => pieceAt b c m x n) ys]

theorem testPacks_ok {a b c : Bool} {m n : Nat} (hm : m < orders a) (hn : n < orders a)
    {xs : Source} {zs : List Packets.Pack} (hv : ∀ x ∈ xs.flatten, Valid a c x)
    (h : testPacks a b m xs zs = true) :
    Packets.stream (!a) (width a) (sample b c m n) xs.flatten =
      Packets.stream (!a) (width a) (project n) zs := by
  rw [← Packets.flatten]
  apply Packets.equal
  simp only [testPacks,Nat.beq_eq,Bool.and_eq_true] at h
  induction xs generalizing zs with
  | nil =>
    have : zs = [] := by simpa using h.1.symm
    subst zs
    exact .nil
  | cons ys xs ih =>
    cases zs with
    | nil => simp at h
    | cons z zs =>
      simp only [List.length_cons,Nat.succ.injEq,List.zip_cons_cons,List.all_cons,
        Bool.and_eq_true] at h
      rw [List.flatten_cons] at hv
      exact .cons (testPack_ok hm hn (fun _ hx => hv _ (List.mem_append_left _ hx)) h.2.1)
        (ih (fun _ hx => hv _ (List.mem_append_right _ hx)) ⟨h.1,h.2.2⟩)

end TrackBatch.Wide
