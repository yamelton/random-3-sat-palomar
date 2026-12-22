module
public import TrackSlope.Encoding
import all TrackSlope.Encoding
public import TrackBatch.RadixFold
import all TrackBatch.RadixFold
@[expose] public section


/-! A segment of one slope row. Prices start in the least significant
32-bit digit. Biased transpose coefficients run in the opposite direction
at width 128. The nonnegative flag sums any violations of the bounds. -/
namespace TrackSlope
open ThreeSat TrackBatch Finset
set_option maxHeartbeats 1500000
set_option maxRecDepth 8192

structure Acc where
  q : ℕ
  aw : ℕ
  atot : ℕ
  bad : ℕ
  vp : ℕ
  vn : ℕ
  a2 : ℕ
  b2 : ℕ
  e2 : ℕ
  deriving Inhabited, Repr

namespace Acc

def data (x : Acc) : Radix.Data := ⟨x.aw,x.atot⟩

def empty : Acc := ⟨0,0,0,0,0,0,0,0,0⟩

def singleton (x : Cell) : Acc :=
  let p := x.ap+2^50
  let a := p-x.an
  let bad := x.an-p+(a-2^51)+(x.q-65536)
  ⟨x.q,a,a,bad,x.vp,x.vn,x.a2,x.b2,x.e2⟩

def join (n m : ℕ) (x y : Acc) : Acc :=
  ⟨Nat.add x.q (Nat.shiftLeft y.q (Nat.mul 32 n)),
   Nat.add (Nat.shiftLeft x.aw (Nat.mul 128 m)) y.aw,
   Nat.add x.atot y.atot,Nat.add x.bad y.bad,
   Nat.add x.vp y.vp,Nat.add x.vn y.vn,
   Nat.add x.a2 y.a2,Nat.add x.b2 y.b2,Nat.add x.e2 y.e2⟩

def Bound (c : Slope.Cell) : Prop :=
  0 ≤ c.q ∧ c.q ≤ 65536 ∧ -(2^50) ≤ c.a ∧ c.a ≤ 2^50

def price (f : ℕ → Slope.Cell) (i j : ℕ) := (f (i+j)).q.toNat
def alpha (f : ℕ → Slope.Cell) (i j : ℕ) := ((f (i+j)).a + 2^50).toNat

structure Checked (f : ℕ → Slope.Cell) (start n : ℕ) (x : Acc) : Prop where
  bound : ∀ j < n, Bound (f (start+j))
  q : x.q = (Radix.packed false 32 n (price f start)).word
  a : x.data = Radix.packed true 128 n (alpha f start)
  v : (∑ j ∈ range n, (f (start+j)).v) = (x.vp:ℤ)-x.vn
  a2 : (∑ j ∈ range n, (f (start+j)).a^2) = (x.a2:ℤ)
  b2 : (∑ j ∈ range n, (f (start+j)).b^2) = (x.b2:ℤ)
  e2 : (∑ j ∈ range n, (f (start+j)).e^2) = (x.e2:ℤ)

def Valid (f : ℕ → Slope.Cell) (start n : ℕ) (x : Acc) : Prop :=
  x.bad = 0 → Checked f start n x

namespace Valid
variable {f g : ℕ → Slope.Cell} {i n m : ℕ} {x y : Acc}

theorem zero (f : ℕ → Slope.Cell) (i : ℕ) : Valid f i 0 empty := by
  intro _
  constructor <;> simp [empty,data,Radix.packed,Radix.forward,Radix.backward]

theorem single {c : Cell} (h : c.Correct (f i)) : Valid f i 1 (singleton c) := by
  intro e
  change c.an-(c.ap+2^50) + (c.ap+2^50-c.an-2^51) + (c.q-65536) = 0 at e
  have ha := h.a
  have hq := h.q
  have aq : price f i 0 = c.q := by rw [price,Nat.add_zero,hq,Int.toNat_natCast]
  have aa : alpha f i 0 = c.ap+2^50-c.an := by rw [alpha,Nat.add_zero]; omega
  constructor
  · intro j hj
    obtain rfl : j = 0 := by omega
    rw [Nat.add_zero,Bound]
    omega
  · rw [Radix.packed_one,aq]
    rfl
  · rw [Radix.packed_one,aa]
    rfl
  · simpa only [sum_range_one,Nat.add_zero] using! h.v
  · simpa only [sum_range_one,Nat.add_zero] using! h.a2
  · simpa only [sum_range_one,Nat.add_zero] using! h.b2
  · simpa only [sum_range_one,Nat.add_zero] using! h.e2

theorem join (h : Valid f i n x) (k : Valid f (i+n) m y) :
    Valid f i (n+m) (Acc.join n m x y) := by
  intro e
  change x.bad+y.bad = 0 at e
  have a := h (by omega)
  have b := k (by omega)
  constructor
  · intro j hj
    by_cases hjn : j < n
    · exact a.bound j hjn
    · rw [show i+j=i+n+(j-n) by omega]
      exact b.bound _ (by omega)
  · have eq : (fun j => price f i (n+j)) = price f (i+n) := by
      funext j
      rw [price,price,Nat.add_assoc]
    rw [Radix.packed_add,eq]
    change x.q + Nat.shiftLeft y.q (32*n) = _
    rw [a.q,b.q]
    rfl
  · have eq : (fun j => alpha f i (n+j)) = alpha f (i+n) := by
      funext j
      rw [alpha,alpha,Nat.add_assoc]
    rw [Radix.packed_add,eq,← a.a,← b.a]
    rfl
  · change _ = ((x.vp+y.vp:ℕ):ℤ)-((x.vn+y.vn:ℕ):ℤ)
    have he := b.v
    simp only [Nat.add_assoc] at he
    rw [sum_range_add,a.v,he,Int.natCast_add,Int.natCast_add]
    ring
  · change _ = ((x.a2+y.a2:ℕ):ℤ)
    have he := b.a2
    simp only [Nat.add_assoc] at he
    rw [sum_range_add,a.a2,he,Int.natCast_add]
  · change _ = ((x.b2+y.b2:ℕ):ℤ)
    have he := b.b2
    simp only [Nat.add_assoc] at he
    rw [sum_range_add,a.b2,he,Int.natCast_add]
  · change _ = ((x.e2+y.e2:ℕ):ℤ)
    have he := b.e2
    simp only [Nat.add_assoc] at he
    rw [sum_range_add,a.e2,he,Int.natCast_add]

theorem congr (h : Valid f i n x) (he : ∀ j < n, f (i+j) = g (i+j)) : Valid g i n x := by
  intro e
  have a := h e
  constructor
  · intro j hj
    rw [← he j hj]
    exact a.bound _ hj
  · rw [a.q,Radix.packed_ext false 32 n (f:=price f i) (g:=price g i)
      (fun j hj => by rw [price,price,he j hj])]
  · rw [a.a,Radix.packed_ext true 128 n (f:=alpha f i) (g:=alpha g i)
      (fun j hj => by rw [alpha,alpha,he j hj])]
  · rw [← a.v]
    exact sum_congr rfl fun j hj => by rw [he j (mem_range.mp hj)]
  · rw [← a.a2]
    exact sum_congr rfl fun j hj => by rw [he j (mem_range.mp hj)]
  · rw [← a.b2]
    exact sum_congr rfl fun j hj => by rw [he j (mem_range.mp hj)]
  · rw [← a.e2]
    exact sum_congr rfl fun j hj => by rw [he j (mem_range.mp hj)]

end Valid

def fold (c : ℕ → Cell) (start : ℕ) : ℕ → Acc
  | 0 => empty
  | n+1 => join n 1 (fold c start n) (singleton (c (start+n)))

theorem fold_valid {c : ℕ → Cell} {f : ℕ → Slope.Cell} {start n : ℕ}
    (h : ∀ j < n, (c (start+j)).Correct (f (start+j))) : Valid f start n (fold c start n) := by
  induction n with
  | zero => exact Valid.zero f start
  | succ n ih => exact (ih (fun j hj => h j (by omega))).join (Valid.single (h n (by omega)))

end Acc
end TrackSlope
