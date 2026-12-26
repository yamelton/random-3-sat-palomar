module
public import TrackGrams.WinPaired
import all TrackGrams.WinPaired
public import TrackGrams.WinRadius
import all TrackGrams.WinRadius
public import TrackBatch.Index
import all TrackBatch.Index
public import TrackBatch.ColumnArithmetic
import all TrackBatch.ColumnArithmetic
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

namespace Paired

/-- Keep the signed numerator as two natural numbers. The positive result
test certifies that subtracting the negative part did not truncate. -/
def charge (f : ℤ) (w z p q : ℕ) :=
  let d := Nat.shiftLeft 1000000 146
  let a := Nat.add (Nat.add (Nat.shiftLeft f.toNat 202) (Nat.shiftLeft d 63)) (Nat.mul w q)
  let c := Nat.add (Nat.shiftLeft (-f).toNat 202) (Nat.mul w p)
  Nat.ble 1 z && Nat.beq z (Nat.div (Nat.sub a c) d)

theorem charge_eq {f : ℤ} {w z p q : ℕ} (h : charge f w z p q = true) :
    (z : ℤ) - Gram.code =
      ((f*2^202 - (w:ℤ)*((p:ℤ)-q))*2^56) / (2^202*1000000) := by
  let d : ℕ := 1000000 <<< 146
  let a := (f.toNat <<< 202) + (d <<< 63) + w*q
  let c := ((-f).toNat <<< 202) + w*p
  have he : (a:ℤ) - c = f*2^202 - (w:ℤ)*((p:ℤ)-q) + (Gram.code:ℤ)*d := by
    have hf : (f.toNat:ℤ) - (-f).toNat = f := by omega
    unfold a c Gram.code
    simp only [Nat.shiftLeft_eq]
    push_cast
    linear_combination (2:ℤ)^202 * hf
  unfold charge at h
  simp only [Bool.and_eq_true,Nat.ble_eq,Nat.beq_eq] at h
  change 1 ≤ z ∧ z = (a-c)/d at h
  have hh := TrackBatch.Columns.unbias (by decide : d ≠ 0) he (by omega)
  rw [h.2,hh,add_sub_cancel_right,
    show (2:ℤ)^202*1000000 = (d:ℤ)*2^56 by decide,
    Int.mul_ediv_mul_of_pos_left _ _ (by decide : (0:ℤ)<2^56)]

def bill (b : Band) (r : ℕ → ℕ) (i j z n : ℕ) (u v : Radix.Data) :=
  let p := Radix.pos 128 n (2^64) (2^47) u v
  let q := Radix.neg (2^64) (2^47) u v
  let w := 2000000 * r (5+i/2) * r (5+j/2)
  let f := bif Nat.beq i j then b.f else 0
  let same := imaginary i == imaginary j
  charge f w z (bif same then p else q) (bif same then q else p)

theorem bill_eq {b : Band} {r : ℕ → ℕ} {i j z n : ℕ} {u v : Radix.Data}
    (h : bill b r i j z n u v = true) :
    (z:ℤ) - Gram.code = formula b r i j
      (flipSign i (flipSign j (Radix.inner 128 n (2^64) (2^47) u v))) := by
  unfold bill at h
  have he := charge_eq h
  have hd : (bif Nat.beq i j then b.f else 0) = delta b.f i j := by
    by_cases hij : i = j <;> simp [hij,delta]
  rw [hd] at he
  rw [he,formula,show Tint.R^2*S^2*Slope.unit = 2^202 by decide,
    show Linear.norm = 2^56 by decide,show Limit.scale = 1000000 by decide]
  simp only [flipSign,Radix.inner]
  cases imaginary i <;> cases imaginary j <;>
    simp <;> ring_nf

def cell (b : Band) (r : ℕ → ℕ) (i j z : ℕ) (x y : Radix.Data) :=
  let k := Nat.div b.s 4
  let n := 2*k
  bif Nat.beq (4*k) b.s && paired (imaginary j) n y.word then
    let a := bif imaginary j then merge true n x.word else merge false n x.word
    let u := data (weave k a)
    let v := data (weave k (Reblock.odd 128 n y.word))
    bill b r i j z n u v
  else decide ((z:ℤ) - Gram.code = formula b r i j (dot b.s i j x y))

theorem cell_ok {b : Band} {r : ℕ → ℕ} {i j z : ℕ} {x y : Radix.Data}
    (h : cell b r i j z x y = true) :
    (z:ℤ) - Gram.code = formula b r i j (dot b.s i j x y) := by
  unfold cell at h
  dsimp only at h
  cases hg : Nat.beq (4*Nat.div b.s 4) b.s &&
      paired (imaginary j) (2*Nat.div b.s 4) y.word with
  | false =>
    rw [hg,Bool.cond_false] at h
    exact of_decide_eq_true h
  | true =>
    rw [hg,Bool.cond_true] at h
    have hh := bill_eq h
    rw [hh]
    unfold dot
    cases hj : imaginary j <;> rw [hj] at hg <;>
      simp only [inner,hg,Bool.cond_false,Bool.cond_true,small]

#print axioms cell_ok
end Paired

def entry (M : ℕ → Cols.Pair) (b : Band) (r : ℕ → ℕ) (q : ℕ) (i j : ℕ) :=
  let x := weighted b.s q (spectral M b.s i false)
  let y := spectral M b.s j true
  formula b r i j (Paired.dot b.s i j x y)

def rowCheck (M : ℕ → Cols.Pair) (b : Band) (r : ℕ → ℕ) (q : ℕ) (i z : ℕ) :=
  let x := weighted b.s q (spectral M b.s i false)
  Gram.allBelow (fun j =>
    Paired.cell b r i j (Dense.digit 64 z j) x (spectral M b.s j true)) (i+1)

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
    unfold rowCheck at row
    dsimp only at row
    have h' : (Dense.digit 64 (W a) c : ℤ) - Gram.code = entry M b r q a c :=
      Paired.cell_ok (Gram.allBelow_true.mp row c (by omega))
    have hy := spectral_ok hm hs hu (show c < 172 by omega) true
    have hx := weighted_eq hu (spectral_ok hm hs hu ha false) (q:=Dense.digit 32 Q)
      (fun l _ => hbound l)
    rw [← spread_eq _ hu] at hx
    rw [entry,hq,Paired.dot_eq hl hu hx hy,dot_eq hm hs hu hl ha (by omega) hQ hbound] at h'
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
