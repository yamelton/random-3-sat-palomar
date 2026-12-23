module
public import TrackGrams.RawSeed
import all TrackGrams.RawSeed
public import TrackGrams.GramPrefix
import all TrackGrams.GramPrefix
public import TrackOrbitPanel.Scalars
import all TrackOrbitPanel.Scalars
@[expose] public section


/-! Literal polynomial coefficients and moments are read from a table
of verified interval values. The finite sums keep the published order. -/
namespace TrackGrams.Seed
open SPA SPA.Global SPA.ThreeBox
open OrbitPanel (R Z)
set_option maxHeartbeats 320000
set_option maxRecDepth 8192

def item (v : RawGram) (i : ℕ) : R :=
  ⟨⟨digit v.lower i,bias640⟩,⟨digit v.upper i,bias640⟩⟩

def terms (v : RawGram) (n : ℕ) := List.ofFn fun i : Fin n => item v i

def momentAt (m : RawGram) (i : ℕ) :=
  bif Nat.ble i 17 then item m i else R.bad

def empty (x : R) :=
  Nat.beq x.l.p x.l.n && Nat.beq x.h.p x.h.n

def term (m : RawGram) (i j : ℕ) (x y : R) :=
  bif empty x || empty y then R.zero
  else bif Nat.beq (Nat.mod (Nat.add i j) 2) 0 then
    (x.mul y).mul (momentAt m (Nat.div (Nat.add i j) 2))
  else R.bad

def fold (f : ℕ → R → R) : ℕ → List R → R
  | _, [] => R.zero
  | i, a::as => (f i a).add (fold f (i+1) as)

def product (p q : List R) (m : RawGram) :=
  fold (fun i a => fold (fun j b => term m i j a b) 0 q) 0 p

theorem item_eq (v : RawGram) (i : ℕ) : (item v i).asI = v.get i := rfl

theorem terms_eq (v : RawGram) (n : ℕ) :
    (terms v n).map R.asI = (row v.get n).toList := by
  rw [terms,List.map_ofFn,row,Array.toList_ofFn]
  rfl

private theorem getD_eq (f : ℕ → I) {n i : ℕ} (h : i < n) :
    (row f n).getD i invalid = f i := by
  have hh : i < (row f n).size := by simpa using h
  rw [Array.getD,dif_pos hh]
  exact (getElem!_pos (row f n) i hh).symm.trans (row_get _ h)

theorem momentAt_eq (m : RawGram) (i : ℕ) :
    (momentAt m i).asI = (row m.get 18).getD i invalid := by
  by_cases h : i < 18
  · rw [momentAt,Nat.ble_eq.mpr (show i≤17 by omega),cond_true,item_eq,getD_eq m.get h]
  · have hb : Nat.ble i 17 = false := by simp [← Bool.not_eq_true]; omega
    rw [momentAt,hb,cond_false,R.asI_bad,Array.getD,dif_neg (show ¬i < (row m.get 18).size from by simpa using h)]

theorem empty_eq (x : R) :
    empty x = (decide (x.asI.lo=0) && decide (x.asI.hi=0)) := by
  apply Bool.eq_iff_iff.mpr
  simp only [empty,Bool.and_eq_true,Nat.beq_eq,decide_eq_true_eq,R.asI,Z.val]
  erw [decide_eq_true_eq,decide_eq_true_eq]
  omega

theorem term_eq (m : RawGram) (i j : ℕ) (x y : R) :
    (term m i j x y).asI = gramCell (row m.get 18) i j x.asI y.asI := by
  change (bif empty x || empty y then R.zero else bif Nat.beq ((i+j)%2) 0 then
    (x.mul y).mul (momentAt m ((i+j)/2)) else R.bad).asI = _
  simp only [empty_eq,Bool.cond_eq_ite,Nat.beq_eq,gramCell]
  split
  · exact R.asI_zero
  split
  · rw [R.mul_eq,R.mul_eq,momentAt_eq]
  · exact R.asI_bad

theorem fold_eq (f : ℕ → R → R) (g : ℕ → I → I) (h : ∀ i x, (f i x).asI=g i x.asI)
    (k : ℕ) (p : List R) : (fold f k p).asI = gramFold g k (p.map R.asI) := by
  induction p generalizing k with
  | nil => exact R.asI_zero
  | cons x p ih =>
    rw [fold,R.add_eq,h,ih,List.map_cons,gramFold]

theorem product_eq (p q : List R) (m : RawGram) :
    (product p q m).asI =
    gramFold (fun i a => gramFold (fun j b => gramCell (row m.get 18) i j a b) 0
      (q.map R.asI)) 0 (p.map R.asI) := by
  refine fold_eq _ _ (fun i x => ?_) 0 p
  exact fold_eq _ _ (fun j y => term_eq m i j x y) _ _

theorem test_row {v : RawGram} {m : Box} {n : ℕ} (h : v.test m n=true) :
    m = row v.get n := by
  obtain ⟨s,t⟩ := Bool.and_eq_true_iff.mp h
  have E : m.size=n := of_decide_eq_true s
  refine arr_eq (E.trans (row_size _ _).symm) ?_
  intro i hi
  have H := hi.trans_eq E
  obtain ⟨l,u⟩ := of_decide_eq_true
    (Bool.and_eq_true_iff.mp (List.all_eq_true.mp t i (List.mem_range.mpr H))).2
  rw [row_get _ H]
  exact ibox_eq l u

def chunk (u : ℕ → RawGram) (n r : ℕ) := u (Nat.add (Nat.mul n 18) r)

def sequence (u : ℕ → RawGram) (n r : ℕ) := terms (chunk u n r) (len n r)

def element (u : ℕ → RawGram) (n r c : ℕ) :=
  product (sequence u n r) (sequence u n c) (chunk u n 17)

def Verified (u : ℕ → RawGram) := Table.Valid RawGram test 0 144 u

theorem chunk_eq {u : ℕ → RawGram} (h : Verified u) {n : ℕ} (hn : n<8) {r : ℕ} (hr : r≤17) :
    data n r = row (chunk u n r).get (len n r) := by
  have ht := h (18*n+r) (by omega) (by omega)
  rw [test,show (18*n+r)/18=n by omega,show (18*n+r)%18=r by omega] at ht
  rw [chunk,Nat.add_eq,Nat.mul_eq,Nat.mul_comm n]
  exact test_row ht

theorem seq_eq {u : ℕ → RawGram} (h : Verified u) {n : ℕ} (hn : n<8) {r : ℕ} (hr : r<17) :
    (sequence u n r).map R.asI = (features n 17)[r]!.toList := by
  rw [sequence,terms_eq,← chunk_eq h hn (by omega),data,if_neg (by omega),features,get_ofFn _ hr]
  rfl

theorem elem_eq {u : ℕ → RawGram} (h : Verified u) {n : ℕ} (hn : n<8) {r c : ℕ}
    (hr : r<17) (hc : c<17) :
    (element u n r c).asI =
      gramEntry (features n 17)[r]! (features n 17)[c]! (evenMoments n 17) := by
  have he : evenMoments n 17 = row (chunk u n 17).get 18 := by
    rw [← Moment.moments_eq]
    exact chunk_eq h hn (r:=17) le_rfl
  rw [element,product_eq,seq_eq h hn hr,seq_eq h hn hc,gramEntry,he]

end TrackGrams.Seed
