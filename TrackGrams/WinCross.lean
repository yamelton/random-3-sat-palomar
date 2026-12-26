module
public import TrackGrams.WinSigns
import all TrackGrams.WinSigns
public import TrackGrams.WinRadius
import all TrackGrams.WinRadius
public import TrackBatch.Index
import all TrackBatch.Index
@[expose] public section


/-! Reduction from the split-radix high block to a symmetric matrix,
using exact products and retaining the signed integer rounding. -/
namespace TrackHigh
open ThreeSat Packet Radar Cascade TrackBatch TrackPower
open TrackPower.Window (GridOK Mat)
set_option maxHeartbeats 240000
set_option maxRecDepth 8192
set_option exponentiation.threshold 2048

open Finset TrackMidpoint Linear

theorem arr_lookup {α : Type} [Inhabited α] {i n : ℕ} (f : ℕ → α) (hi : i < n) :
    Radar.get (arr n f) i = f i := by
  simp [Radar.get,arr,Array.getD,hi]

theorem exact_eq (s : ℕ) (a b : Big) :
    Cascade.exact (split s radix a) (extended s b) =
      ∑ l ∈ range s, val a l*val b l := by
  simp only [Cascade.exact,extended,exactDot_eq,oneDot_eq,mul_sum,← sum_add_distrib]
  refine sum_congr rfl fun l _ => ?_
  change radix*(val a l*val (b.map (· / radix)) l) + val (b.map (· % radix)) l*val a l =
    val a l*val b l
  have he := split_val (n:=s) radix b l
  change radix*val (b.map (· / radix)) l + val (b.map (· % radix)) l = val b l at he
  rw [← he]
  ring

theorem upper_eq {i j m : ℕ} (B : Chart) (s : ℕ) (p : Big)
    (hi : i < more m) (hj : j < more m) :
    Cascade.exact (get (highRows B m s p) i).1 (get (highRows B m s p) j).2 =
      cross B p s i j := by
  simp only [highRows,arr_lookup _ hi,arr_lookup _ hj,upperRow,exact_eq]
  refine sum_congr rfl fun l hl => ?_
  simp only [column,val_tab _ (mem_range.mp hl),mul_assoc]

def formula (b : Band) (r : ℕ → ℕ) (i j : ℕ) (d : ℤ) :=
  let base := Tint.R^2*S^2*Slope.unit
  let w := 2 * (r (5+i/2) : ℤ) * (r (5+j/2) : ℤ)
  ((delta b.f i j * base - w*d*Limit.scale)*Linear.norm)/(base*Limit.scale)

theorem formula_eq {b : Band} {r : ℕ → ℕ} {v u : Big}
    (hr : ∀ j < 91, val v j = (r j : ℤ))
    {i j : ℕ} (hi : i < 172) (hj : j < 172) (B : Chart) :
    high b v (highRows B 91 b.s u) i j = formula b r i j (cross B u b.s i j) := by
  unfold high
  simp only [upper_eq B b.s u (show i < more 91 from hi) (show j < more 91 from hj),
    Cascade.first,hr (5+i/2) (by omega),hr (5+j/2) (by omega)]
  rfl

theorem transpose (b : Band) (r : ℕ → ℕ) (B : Chart) (u : Big) (i j : ℕ) :
    formula b r i j (cross B u b.s i j) = formula b r j i (cross B u b.s j i) := by
  have h : cross B u b.s i j = cross B u b.s j i := by
    exact sum_congr rfl fun l _ => by rw [mul_comm (signed _ _) (signed _ _)]
  have he : delta b.f i j = delta b.f j i := by simp [delta,eq_comm]
  unfold formula
  rw [h,he]
  ring_nf

def matrix (W : ℕ → ℕ) (i j : ℕ) :=
  bif Nat.ble j i then Dense.digit 64 (W i) j else Dense.digit 64 (W j) i

def entry (M : ℕ → Cols.Pair) (b : Band) (r : ℕ → ℕ) (q : ℕ) (i j : ℕ) :=
  let x := weighted b.s q (spectral M b.s i false)
  let y := spectral M b.s j true
  formula b r i j (dot b.s i j x y)

def rowCheck (M : ℕ → Cols.Pair) (b : Band) (r : ℕ → ℕ) (q : ℕ) (i z : ℕ) :=
  Gram.allBelow (fun j => decide ((Dense.digit 64 z j : ℤ) - Gram.code =
    entry M b r q i j)) (i+1)

def Rows (M : ℕ → Cols.Pair) (b : Band) (r : ℕ → ℕ) (q : ℕ) (W : ℕ → ℕ) :=
  Index.Segment (fun i z => rowCheck M b r q i z = true) 0 172 W

theorem row_entry {M : ℕ → Cols.Pair} {B : Chart} {b : Band} {r W : ℕ → ℕ}
    (hm : Cols.Correct 91 B M) (hs : b.s ≤ B.size) (hu : b.s ≤ 11200)
    (hl : 0 < b.s) {Q q : ℕ} {u : Big}
    (hQ : ∀ l, val u l = (Dense.digit 32 Q l : ℤ))
    (hbound : ∀ l, Dense.digit 32 Q l ≤ 65536)
    (hq : q = spread b.s Q) (hw : Rows M b r q W)
    (i : ℕ) (hi : i < 172) (j : ℕ) (hj : j < 172) :
    Gram.decode (matrix W) i j = formula b r i j (cross B u b.s i j) := by
  have h (a : ℕ) (ha : a < 172) (c : ℕ) (hc : c ≤ a) :
      (Dense.digit 64 (W a) c : ℤ) - Gram.code = formula b r a c (cross B u b.s a c) := by
    have row : rowCheck M b r q a (W a) = true := Index.atIndex hw a ha
    have h' := of_decide_eq_true (Gram.allBelow_true.mp row c (by omega))
    rw [entry,hq,dot_eq hm hs hu hl ha (by omega) hQ hbound] at h'
    exact h'
  rw [Gram.decode,matrix]
  cases he : Nat.ble j i with
  | true => exact h i hi j (Nat.ble_eq.mp he)
  | false =>
    rw [transpose b r B u i j]
    have hn : ¬ j ≤ i := by rw [← Nat.ble_eq,he]; decide
    exact h j hj i (by omega)

theorem check {M : ℕ → Cols.Pair} {B : Chart} {b : Band} {r W : ℕ → ℕ}
    (hm : Cols.Correct 91 B M) (hs : b.s ≤ B.size) (hu : b.s ≤ 11200)
    (hl : 0 < b.s) {Q q : ℕ} {u v : Big}
    (hQ : ∀ l, val u l = (Dense.digit 32 Q l : ℤ))
    (hbound : ∀ l, Dense.digit 32 Q l ≤ 65536)
    (hr : ∀ j < 91, val v j = (r j : ℤ))
    (hq : q = spread b.s Q) (hw : Rows M b r q W)
    {p : Gram.Plan} (hp : Gram.verify (matrix W) 172 (2^45) (2^32) p = true) :
    highCheck B right.size b.s b v u = true := by
  rw [highCheck,right_size]
  apply Gram.replay_of_eq _ _ _ _ _ hp
  intro i hi j hj
  rw [row_entry hm hs hu hl hQ hbound hq hw i hi j hj,formula_eq hr hi hj]

/-- For the dot products only, use the number of active columns. All the
other band parameters, in particular the diagonal and radii, stay fixed. -/
def takeBand (b : Band) (s : ℕ) : Band := { b with s := s }

theorem cross_prefix {Q cap s : ℕ} {u : Big} (hs : cap ≤ s)
    (hQ : ∀ l, val u l = (Dense.digit 32 Q l : ℤ)) (ht : Q >>> (32*cap) = 0)
    (B : Chart) (i j : ℕ) : cross B u cap i j = cross B u s i j := by
  apply Finset.sum_subset (Finset.range_mono hs)
  intro k _ h
  have hk : cap ≤ k := Nat.le_of_not_lt (fun lt => h (Finset.mem_range.mpr lt))
  obtain ⟨l,rfl⟩ := Nat.exists_eq_add_of_le hk
  rw [hQ]
  have hz : Dense.digit 32 Q (cap+l) = 0 := by
    change (Q >>> (32*(cap+l))) &&& (2^32-1) = 0
    rw [Nat.mul_add,Nat.shiftRight_add,ht]
    simp
  rw [hz,Int.natCast_zero,mul_zero]

theorem checkPrefix {M : ℕ → Cols.Pair} {B : Chart} {b : Band} {r W : ℕ → ℕ}
    {cap : ℕ} (hm : Cols.Correct 91 B M) (hs : b.s ≤ B.size) (hu : b.s ≤ 11200)
    (hl : 0 < cap) (hc : cap ≤ b.s) {Q q : ℕ} {u v : Big} (ht : Q >>> (32*cap) = 0)
    (hQ : ∀ l, val u l = (Dense.digit 32 Q l : ℤ))
    (hbound : ∀ l, Dense.digit 32 Q l ≤ 65536)
    (hr : ∀ j < 91, val v j = (r j : ℤ))
    (hq : q = spread cap Q) (hw : Rows M (takeBand b cap) r q W)
    {p : Gram.Plan} (hp : Gram.verify (matrix W) 172 (2^45) (2^32) p = true) :
    highCheck B right.size b.s b v u = true := by
  rw [highCheck,right_size]
  apply Gram.replay_of_eq _ _ _ _ _ hp
  intro i hi j hj
  rw [formula_eq hr hi hj,← cross_prefix hc hQ ht]
  exact row_entry (b:=takeBand b cap) hm (hc.trans hs) (hc.trans hu) hl
    hQ hbound hq hw i hi j hj

#print axioms checkPrefix

#print axioms check
end TrackHigh
