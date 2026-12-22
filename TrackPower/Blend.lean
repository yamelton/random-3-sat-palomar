module
public import TrackSlope.Row
import all TrackSlope.Row
public import TrackMidpoint.Charge
import all TrackMidpoint.Charge
@[expose] public section


/-! A fused evaluator for a row of slope cells. Two packed words store
all 91 complex sums before unbiasing and integer division. The bound
ensures no carries into adjacent coefficients even at full width. -/
namespace TrackPower.Window
open ThreeSat Packet Radar Linear TrackBatch TrackMidpoint Finset
open TrackSlope (Acc)
set_option maxHeartbeats 1500000
set_option maxRecDepth 8192
set_option exponentiation.threshold 1024

structure Bag where
  q : ℕ
  atot : ℕ
  bad : ℕ
  vp : ℕ
  vn : ℕ
  a2 : ℕ
  b2 : ℕ
  e2 : ℕ
  re : ℕ
  im : ℕ
  deriving Inhabited, Repr

namespace Bag

def extend (x : Bag) (aw : ℕ) : Acc :=
  ⟨x.q,aw,x.atot,x.bad,x.vp,x.vn,x.a2,x.b2,x.e2⟩

def word (x : Bag) (b : Bool) := if b then x.im else x.re

def empty : Bag := ⟨0,0,0,0,0,0,0,0,0,0⟩

def single (q : PackedBeam) (c : TrackSlope.Cell) : Bag :=
  let t := Acc.singleton c
  ⟨t.q,t.atot,t.bad,t.vp,t.vn,t.a2,t.b2,t.e2,
   Nat.mul t.atot q.re.word,Nat.mul t.atot q.im.word⟩

def join (n : ℕ) (x y : Bag) : Bag :=
  ⟨Nat.add x.q (Nat.shiftLeft y.q (Nat.mul 32 n)),
   Nat.add x.atot y.atot,Nat.add x.bad y.bad,
   Nat.add x.vp y.vp,Nat.add x.vn y.vn,
   Nat.add x.a2 y.a2,Nat.add x.b2 y.b2,Nat.add x.e2 y.e2,
   Nat.add x.re y.re,Nat.add x.im y.im⟩

def sumAt (A : Chart) (f : ℕ → Slope.Cell) (i n : ℕ) (b : Bool) (j : ℕ) :=
  ∑ l ∈ range n, Acc.alpha f i l *
    (Linear.val (coord (beam A (i+l)) b) j + 2^47).toNat

structure Valid (A : Chart) (f : ℕ → Slope.Cell) (i n : ℕ) (x : Bag) : Prop where
  acc : ∃ aw, Acc.Valid f i n (x.extend aw)
  packed : x.bad = 0 → ∀ b : Bool, x.word b = Radix.forward 128 91 (sumAt A f i n b) ∧
    ∀ j < 91, sumAt A f i n b j ≤ n*(2^51*2^48)

namespace Valid
variable {A : Chart} {f : ℕ → Slope.Cell} {i n m : ℕ} {x y : Bag}

theorem zero (A : Chart) (f : ℕ → Slope.Cell) (i : ℕ) : Valid A f i 0 empty := by
  refine ⟨⟨0,Acc.Valid.zero _ _⟩,?_⟩
  intro _ b
  simp [empty,word,Radix.forward,sumAt]

theorem single {q : PackedBeam} {c : TrackSlope.Cell} (h : c.Correct (f i))
    (p : Agreement 91 (beam A i) q) : Valid A f i 1 (Bag.single q c) := by
  have v := Acc.Valid.single h
  refine ⟨⟨(Acc.singleton c).aw,v⟩,?_⟩
  intro hz b
  have ha := (v hz).bound 0 (by decide)
  have he : (Acc.singleton c).atot = Acc.alpha f i 0 := by
    have := (v hz).a
    rw [Radix.packed_one] at this
    exact congrArg Radix.Data.total this
  have hb : (Acc.singleton c).atot ≤ 2^51 := by
    rw [he,Acc.alpha]
    have := ha.2.2
    omega
  have hp : Radix.Represents false 128 91 (2^47) (2^48) (if b then q.im else q.re)
      (Linear.val (coord (beam A i) b)) := by
    cases b
    · exact p.re
    · exact p.im
  obtain ⟨u,hu,hv⟩ := hp
  have eq (j : ℕ) (hj : j < 91) :
      sumAt A f i 1 b j = (Acc.singleton c).atot * u j := by
    rw [sumAt,sum_range_one,Nat.add_zero,he]
    have ht := (hv j hj).2
    simp only [Int.natCast_pow,Nat.cast_ofNat] at ht
    rw [← ht,Int.toNat_natCast]
  constructor
  · have hw : (Bag.single q c).word b =
        (Acc.singleton c).atot * (if b then q.im else q.re).word := by cases b <;> rfl
    rw [hw,hu]
    change (Acc.singleton c).atot * Radix.forward 128 91 u = Radix.forward 128 91 (sumAt A f i 1 b)
    rw [Radix.forward,Radix.forward,mul_sum]
    exact sum_congr rfl fun j hj => by rw [eq j (mem_range.mp hj),mul_assoc]
  · intro j hj
    rw [eq j hj,one_mul]
    exact Nat.mul_le_mul hb (hv j hj).1

theorem join (a : Valid A f i n x) (c : Valid A f (i+n) m y) :
    Valid A f i (n+m) (Bag.join n x y) := by
  obtain ⟨r,hr⟩ := a.acc
  obtain ⟨t,ht⟩ := c.acc
  refine ⟨⟨(Acc.join n m (x.extend r) (y.extend t)).aw,hr.join ht⟩,?_⟩
  intro h b
  change x.bad+y.bad = 0 at h
  obtain ⟨hw,hb⟩ := a.packed (by omega) b
  obtain ⟨hw',hb'⟩ := c.packed (by omega) b
  have split (j : ℕ) : sumAt A f i (n+m) b j = sumAt A f i n b j + sumAt A f (i+n) m b j := by
    simp only [sumAt,sum_range_add,Acc.alpha,Nat.add_assoc]
  constructor
  · have eq : (Bag.join n x y).word b = x.word b + y.word b := by cases b <;> rfl
    rw [eq,hw,hw']
    simp only [Radix.forward,split,add_mul,sum_add_distrib]
  · intro j hj
    rw [split,add_mul]
    exact Nat.add_le_add (hb j hj) (hb' j hj)

theorem read (h : Valid A f 0 n x) (ok : x.bad = 0) (hn : n ≤ 11200)
    (b : Bool) (j : ℕ) (hj : j < 91) :
    Dense.digit 128 (x.word b) j = ∑ l ∈ range n,
      ((f l).a + 2^50).toNat * (Linear.val (coord (beam A l) b) j + 2^47).toNat := by
  obtain ⟨hw,hb⟩ := h.packed ok b
  have hr (k : ℕ) (hk : k < 91) : sumAt A f 0 n b k < 2 ^ 128 :=
    (hb k hk).trans_lt ((Nat.mul_le_mul_right _ hn).trans_lt (by decide))
  rw [hw,Acc.digit_forward _ _ _ hr _ hj]
  simp only [sumAt,Acc.alpha,Nat.zero_add]

theorem total (h : Valid A f 0 n x) (ok : x.bad = 0) :
    x.atot = ∑ l ∈ range n, ((f l).a + 2^50).toNat := by
  obtain ⟨a,ha⟩ := h.acc
  simpa only [extend,Acc.data,Acc.alpha,Radix.packed,Nat.zero_add] using
    congrArg Radix.Data.total (ha ok).a

end Valid
end Bag
end TrackPower.Window
