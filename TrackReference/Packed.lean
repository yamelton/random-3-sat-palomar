module
public import TrackReference.Polynomial
import all TrackReference.Polynomial
@[expose] public section


namespace TrackReference.Packed
open ThreeSat ThreeSat.Propagation TrackReference.Polynomial Finset
set_option maxHeartbeats 600000
set_option maxRecDepth 8192
set_option exponentiation.threshold 512

abbrev V := List ℤ
abbrev M := List V

def val (L : V) (i : ℕ) := L[i]?.getD 0
def row (R : M) (i : ℕ) := R[i]?.getD []
def entries (R : M) (i : ℕ) := val (row R i)

theorem val_array (L : V) (i : ℕ) : read L.toArray i = val L i := by
  simp [ThreeSat.Propagation.read,val]

theorem val_cons (a : ℤ) (L : V) (i : ℕ) : val (a::L) (i+1) = val L i := by
  simp [val]

theorem val_take (L : V) {i n : ℕ} (h : i < n) :
    val (L.take n) i = val L i := by rw [val,List.getElem?_take_of_lt h]; rfl

theorem val_drop (L : V) (i n : ℕ) :
    val (L.drop n) i = val L (n+i) := by rw [val,List.getElem?_drop]; rfl

theorem val_zip (f : ℤ → ℤ → ℤ) (X Y : V) {i : ℕ}
    (hx : i < X.length) (hy : i < Y.length) :
    val (List.zipWith f X Y) i = f (val X i) (val Y i) := by
  simp [val,List.getElem?_zipWith,List.getElem?_eq_getElem hx,List.getElem?_eq_getElem hy]

theorem val_map (f : ℤ → ℤ) (L : V) {i : ℕ} (hi : i < L.length) :
    val (L.map f) i = f (val L i) := by simp [val,hi]

theorem val_rowmap (f : V → ℤ) (R : M) {i : ℕ} (hi : i < R.length) :
    val (R.map f) i = f (row R i) := by simp [val,row,hi]

theorem val_mem (L : V) {i : ℕ} (hi : i < L.length) : val L i ∈ L := by
  simp [val,hi,List.getElem_mem]

theorem row_mem (R : M) {i : ℕ} (hi : i < R.length) : row R i ∈ R := by
  simp [row,hi,List.getElem_mem]

def sum (L : V) := @List.sum ℤ Int.instAdd ⟨Int.ofNat 0⟩ L
def dot (L K : V) := sum (List.zipWith (·*·) L K)

theorem list_sum (L : V) : sum L = ∑ i ∈ range L.length, val L i := by
  induction L with
  | nil => simp [sum]
  | cons a L ih =>
    rw [List.length_cons,sum_range_succ']
    simp only [val_cons,show val (a::L) 0 = a from rfl,← ih]
    simp [sum,add_comm]

theorem dot_sum (L K : V) {n : ℕ} (hl : L.length = n) (hk : K.length = n) :
    dot L K = ∑ i ∈ range n, val L i * val K i := by
  rw [dot,list_sum,List.length_zipWith,hl,hk,min_self]
  exact sum_congr rfl fun i hi => val_zip _ _ _ (by rw [hl]; exact mem_range.mp hi)
    (by rw [hk]; exact mem_range.mp hi)

def horner (B : ℤ) : V → ℤ :=
  List.rec (motive := fun _ => ℤ) 0 (fun x _ y => x+B*y)

theorem horner_eq (B : ℤ) (L : V) : horner B L = poly B L.length (val L) := by
  induction L with
  | nil => simp [horner,poly]
  | cons x L ih =>
    rw [List.length_cons,poly_succ]
    simp only [val_cons,← ih]
    rfl

theorem poly_add (B : ℤ) (n m : ℕ) (f : ℕ → ℤ) :
    poly B (n+m) f = poly B n f + B^n * poly B m (fun i => f (n+i)) := by
  unfold poly
  rw [sum_range_add,mul_sum]
  congr 1
  apply sum_congr rfl
  intro i _
  rw [pow_add,mul_left_comm]

theorem poly_congr (B : ℤ) (n : ℕ) {f g : ℕ → ℤ} (h : ∀ i < n, f i = g i) :
    poly B n f = poly B n g :=
  sum_congr rfl (fun i hi => by rw [h i (mem_range.mp hi)])

def pack (B : ℤ) (w : ℕ) : ℕ → V → ℤ :=
  Nat.rec (fun _ => 0) (fun _ ih L => horner B (L.take w) + B^w * ih (L.drop w))

theorem pack_eq (B : ℤ) (w h : ℕ) (L : V) (hl : L.length = h*w) :
    pack B w h L = poly B (h*w) (val L) := by
  induction h generalizing L with
  | zero => simp [pack,poly]
  | succ h ih =>
    have he : (h+1)*w = w+h*w := by rw [Nat.succ_mul,add_comm]
    have ht : (L.take w).length = w := by rw [List.length_take,hl,he]; omega
    have hd : (L.drop w).length = h*w := by rw [List.length_drop,hl,he]; omega
    change horner B (L.take w) + B^w * pack B w h (L.drop w) = _
    rw [horner_eq,ht,ih _ hd,he,poly_add]
    rw [poly_congr B w (f := val (L.take w)) (g := val L) (fun _ hi => val_take L hi)]
    rw [show val (L.drop w) = (fun i => val L (w+i)) from funext (fun i => val_drop L i w)]

def columns (B : ℤ) (w : ℕ) : ℕ → V → V :=
  Nat.rec (fun _ => List.replicate w 0)
    (fun _ ih L => List.zipWith (fun x y => x+B^w*y) (L.take w) (ih (L.drop w)))

theorem columns_eq (B : ℤ) (w h : ℕ) (L : V) (hl : L.length = h*w) :
    (columns B w h L).length = w ∧
      ∀ a < w, val (columns B w h L) a = poly (B^w) h (fun k => val L (k*w+a)) := by
  induction h generalizing L with
  | zero =>
    change (List.replicate w (0:ℤ)).length = w ∧ _
    refine ⟨List.length_replicate,fun a ha => ?_⟩
    change val (List.replicate w 0) a = _
    simp [poly,val,ha]
  | succ h ih =>
    have hlen : L.length = h*w+w := by rw [hl,Nat.succ_mul]
    have ht : (L.take w).length = w := by rw [List.length_take,hlen]; omega
    have hd : (L.drop w).length = h*w := by rw [List.length_drop,hlen]; omega
    obtain ⟨hs,hv⟩ := ih _ hd
    let A := List.zipWith (fun x y => x+B^w*y) (L.take w) (columns B w h (L.drop w))
    change A.length = w ∧ ∀ a < w, val A a = _
    refine ⟨by rw [show A.length = _ from List.length_zipWith,ht,hs,min_self],?_⟩
    intro a ha
    unfold A
    rw [val_zip _ _ _ (by omega) (by omega),val_take _ ha,hv _ ha,poly_succ]
    simp only [zero_mul,zero_add,val_drop,Nat.succ_mul]
    congr 2
    exact poly_congr _ _ fun k _ => by rw [show w + (k*w+a) = k*w+w+a by omega]

def W := 38
def H := 54
def N := H*W
def B : ℤ := 2^368
def C : ℤ := 2^176
def P : ℤ := 2^365
def modulus := (B^W)^H

def bound (M : ℤ) (v : V) := v.all fun x => decide (|x| ≤ M)
def good (M : ℤ) (v : V) := decide (v.length = N) && bound M v

theorem good_sound {b : ℤ} {v : V} (h : good b v = true) :
    v.length = N ∧ ∀ i < N, |val v i| ≤ b := by
  obtain ⟨hl,hh⟩ := Bool.and_eq_true_iff.mp h
  have he := of_decide_eq_true hl
  exact ⟨he,fun i hi => of_decide_eq_true
    (List.all_eq_true.mp hh _ (val_mem v (by rwa [he])))⟩

def rowPacks (R : M) := R.map (pack B W H)
def productTest (rows v p : V) :=
  decide (pack B W H p % modulus = dot rows (columns B W H v) % modulus)

def shape (R : M) := decide (R.length = W) && R.all (good C)

theorem shape_sound {R : M} (h : shape R = true) :
    R.length = W ∧ ∀ a < W, (row R a).length = N ∧ ∀ i < N, |entries R a i| ≤ C := by
  obtain ⟨hl,hh⟩ := Bool.and_eq_true_iff.mp h
  have he := of_decide_eq_true hl
  exact ⟨he,fun a ha =>
    good_sound (List.all_eq_true.mp hh _ (row_mem R (by rwa [he])))⟩

theorem product_sound {R : M} {rows v p : V} (hs : shape R = true)
    (hr : rows = rowPacks R) (hv : good C v = true) (hp : good P p = true)
    (ht : productTest rows v p = true) :
    ∀ j < N, action W N (entries R) (val v) j = val p j := by
  obtain ⟨hR,hA⟩ := shape_sound hs
  obtain ⟨hv₁,hv₂⟩ := good_sound hv
  obtain ⟨hp₁,hp₂⟩ := good_sound hp
  obtain ⟨hc₁,hc₂⟩ := columns_eq B W H v hv₁
  have hrows : rows.length = W := by rw [hr,rowPacks,List.length_map,hR]
  have he : dot rows (columns B W H v) = condensed B W H (entries R) (val v) := by
    rw [dot_sum _ _ hrows hc₁,condensed]
    refine sum_congr rfl fun a ha => ?_
    have hat := mem_range.mp ha
    rw [hr,rowPacks,val_rowmap _ _ (by rwa [hR]),hc₂ _ hat,
      pack_eq B W H _ (hA _ hat).1]
    rfl
  have hm : modulus = B^N := by rw [modulus,← pow_mul,N,mul_comm W H]
  have ht' := of_decide_eq_true ht
  rw [he,hm,pack_eq B W H p hp₁] at ht'
  refine injective (by decide : 0 < B) ((compressed B W H (entries R) (val v)).trans
    (show poly B N (val p) ≡ condensed B W H (entries R) (val v) [ZMOD B^N] from ht').symm) ?_
  intro i hi
  refine (abs_sub _ _).trans_lt ((add_le_add
    (action_bound (by decide : 0 < W) (by decide : 0 ≤ C)
      (fun a ha => (hA a ha).2) hv₂ i hi) (hp₂ i hi)).trans_lt ?_)
  decide

end TrackReference.Packed
