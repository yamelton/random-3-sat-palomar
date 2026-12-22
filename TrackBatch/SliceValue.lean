module
public import TrackBatch.SliceFold
import all TrackBatch.SliceFold
@[expose] public section


/-! Exact conversion of rounded column products, including the 13 rows
where 360 products are accumulated before the final division. -/
namespace TrackBatch.Slices
open ThreeSat ThreeSat.Enclosure ThreeSat.Batch ThreeSat.Discount Columns Radix Finset

set_option exponentiation.threshold 1024
set_option maxHeartbeats 300000
set_option maxRecDepth 8192

def bias : Nat := 2^48
def cap : Nat := 2^49
def limit : Nat := 2^46
def coeff : Nat := 2^274
def divisor : Nat := 2^215
def width (a : Bool) : Nat := bif a then 128 else 96

def atom (a b c : Bool) (m n : Nat) (p : Weights.Key) :=
  src a b p m * scaledSrc a c p n

def amount (a b c : Bool) (m n : Nat) (xs : List Weights.Key) (acc : Box) :=
  xs.foldl (fun x p => x + atom a b c m n p) acc

def sourceSum (a b c : Bool) (m n i : Nat) := amount a b c m n (block i) 0

def piece (b c : Bool) (m n : Nat) (r : Row) :=
  product xLimit yLimit (Columns.digit (r.x b) m) (Columns.digit (r.y c) n)

noncomputable def pieceSum (b c : Bool) (m n : Nat) (rs : List Row) :=
  List.rec (motive:=fun _ => Nat) 0 (fun r _ z => Nat.add (piece b c m n r) z) rs

noncomputable def slot (b c : Bool) (m n : Nat) (rs : List Row) :=
  Nat.shiftRight (Nat.sub (Nat.add (pieceSum b c m n rs) (Nat.mul bias divisor))
    (Nat.mul coeff rs.length)) 215

private theorem scale_match : (xLimit:Int) * yLimit = (coeff:Int) * D := by decide +kernel

theorem row_relation {a : Bool} (b c : Bool) {m n : Nat} (hm : m < orders a)
    (hn : n < orders a) {keys : List Weights.Key} {rs : List Row}
    (h : List.Forall₂ (Stored a) keys rs) (acc : Box) :
    (pieceSum b c m n rs : Int) + acc.mid =
      (amount a b c m n keys acc).mid + (coeff:Int)*rs.length ∧
    (amount a b c m n keys acc).err ≤ acc.err + (keys.length:Int)*unitErr := by
  induction h generalizing acc with
  | nil =>
    change (0:Int) + acc.mid = acc.mid + (coeff:Int)*0 ∧ acc.err ≤ acc.err + 0*unitErr
    simp
  | @cons p r keys rs hp _ ih =>
    have hu := (hp m hm b).1
    have hv := (hp n hn c).2
    have he : (piece b c m n r : Int) = (atom a b c m n p).mid + coeff :=
      product_eq hu hv scale_match
    have hb : (atom a b c m n p).err ≤ unitErr := err_pair hu hv
    let x := atom a b c m n p
    have hs := ih (acc+x)
    change ((piece b c m n r + pieceSum b c m n rs : Nat) : Int) + acc.mid =
        (amount a b c m n keys (acc+x)).mid + (coeff:Int)*((r::rs).length:Int) ∧
      (amount a b c m n keys (acc+x)).err ≤ acc.err + ((p::keys).length:Int)*unitErr
    rw [Int.natCast_add,he,List.length_cons,List.length_cons,Int.natCast_add,Int.natCast_add,
      Int.natCast_one, mul_add, add_mul, mul_one, one_mul]
    change (pieceSum b c m n rs : Int) + (acc.mid + x.mid) = _ ∧
        _ ≤ acc.err + x.err + _ at hs
    exact ⟨by unfold x at *; omega, by unfold x at *; omega⟩

theorem center_eq (z : Box) : center z = z.mid/(divisor:Int) := by
  have hd : D = (divisor:Int)*S := by decide +kernel
  rw [center,hd,Int.mul_ediv_mul_of_pos_left _ _ (by decide +kernel : 0 < S)]

theorem pos_slot {a : Bool} (b c : Bool) {m n : Nat} (hm : m < orders a)
    (hn : n < orders a) {keys : List Weights.Key} {rs : List Row}
    (h : List.Forall₂ (Stored a) keys rs) (hp : 0 < slot b c m n rs) :
    (slot b c m n rs : Int) = center (amount a b c m n keys 0) + bias := by
  have he := (row_relation b c hm hn h 0).1
  change (pieceSum b c m n rs : Int) + 0*D = _ at he
  rw [zero_mul,add_zero] at he
  rw [center_eq]
  let p := pieceSum b c m n rs + bias*divisor
  let q := coeff*rs.length
  have hx : (slot b c m n rs) = (p-q)/divisor := by
    change (p-q) >>> 215 = _
    rw [Nat.shiftRight_eq_div_pow]
    rfl
  rw [hx] at hp ⊢
  refine unbias (by decide +kernel) ?_ hp
  unfold p q
  rw [Int.natCast_add,he,Int.natCast_mul,Int.natCast_mul]
  ring

theorem block_fit {a : Bool} (b c : Bool) {m n : Nat} (hm : m < orders a)
    (hn : n < orders a) (i : Nat) {rs : List Row}
    (h : List.Forall₂ (Stored a) (block i) rs) :
    fit (sourceSum a b c m n i) = true := by
  have he := (row_relation b c hm hn h 0).2
  change (sourceSum a b c m n i).err ≤ 0 + _ at he
  rw [zero_add] at he
  have hl : (block i).length ≤ 360 := by
    unfold block
    split <;> simp
  exact decide_eq_true <| (mul_le_mul_of_nonneg_right he
    (by decide +kernel : 0 ≤ S)).trans (fit_extent hl)

end TrackBatch.Slices
