module
public import TrackMidpoint.Columns
import all TrackMidpoint.Columns
public import TrackPower.Dense
import all TrackPower.Dense
public import TrackBatch.Index
import all TrackBatch.Index
public import TrackBatch.Gram
import all TrackBatch.Gram
public import SatOperator
import all SatOperator
@[expose] public section


/-! The operator checker depends on a symmetric input grid. We evaluate
the lower triangle by exact column products and reuse it for both entry
orders in the subsequent fixed-point factorization. -/
namespace TrackMidpoint.Operator
open ThreeSat ThreeSat.Radar TrackBatch Cols
set_option maxHeartbeats 600000
set_option maxRecDepth 8192

def product (r : Nat) (x y : Column) :=
  Radix.inner 128 r (2^47) (2^47) (x.data false) (y.data true)

def value (b : Bool) (r : Nat) (p q : Cols.Pair) (i j : Nat) :=
  ((if i=j then ceiling b*2^94 else 0) -
    1000*(product r p.re q.re + product r p.im q.im))/(1000*2^38)

def entry (b : Bool) (r : Nat) (M : Nat → Cols.Pair) (i j : Nat) :=
  (value b r (M i) (M j) i j + Gram.code).toNat

def Packed (b : Bool) (r : Nat) (M : Nat → Cols.Pair) (i z : Nat) :=
  TrackPower.Dense.assemble 64 (entry b r M i) (i+1) 0 = (z,true)

def tri (w : Nat → Nat) (i j : Nat) :=
  bif Nat.ble j i then TrackPower.Dense.lane w i j else TrackPower.Dense.lane w j i

theorem get_transpose {n : Nat} (A : Chart) {i : Nat} (hi : i < n) :
    get (transpose n A) i =
      (Linear.split A.size radix (column A false i),Linear.split A.size radix (column A true i)) := by
  simp [Radar.get,arr,transpose,Array.getD,hi]

theorem symmetric (b : Bool) {n : Nat} (A : Chart) {i j : Nat} (hi : i < n) (hj : j < n) :
    gramTest b (transpose n A) i j = gramTest b (transpose n A) j i := by
  simp only [gramTest,scalar,get_transpose A hi,get_transpose A hj,Linear.exactDot_eq]
  simp only [eq_comm,mul_comm]

theorem size_bound {r : Nat} (hr : r ≤ 11200) :
    r*r*(2^48*2^48) < Radix.base 128 :=
  lt_of_le_of_lt (Nat.mul_le_mul_right _ (Nat.mul_le_mul hr hr)) (by decide)

theorem product_eq {n : Nat} {A : Chart} {M : Nat → Cols.Pair}
    (h : Correct n A M) (hr : 0 < A.size ∧ A.size ≤ 11200) (a : Bool)
    {i j : Nat} (hi : i < n) (hj : j < n) :
    product A.size ((M i).get a) ((M j).get a) =
      Linear.exactDot radix (Linear.split A.size radix (column A a i))
        (Linear.split A.size radix (column A a j)) :=
  Radix.inner_exact radix hr.1 (size_bound hr.2) ((h i hi a).tab false) ((h j hj a).tab true)

theorem value_eq {n : Nat} {A : Chart} {M : Nat → Cols.Pair}
    (h : Correct n A M) (hr : 0 < A.size ∧ A.size ≤ 11200) (b : Bool)
    {i j : Nat} (hi : i < n) (hj : j < n) :
    value b A.size (M i) (M j) i j = gramTest b (transpose n A) i j := by
  have he := product_eq h hr false hi hj
  have hf := product_eq h hr true hi hj
  simp only [Cols.Pair.get,cond_false,cond_true] at he hf
  rw [value,gramTest,scalar,get_transpose A hi,get_transpose A hj,he,hf]

theorem lower {n : Nat} {A : Chart} {M : Nat → Cols.Pair} {w : Nat → Nat}
    (h : Correct n A M) (hr : 0 < A.size ∧ A.size ≤ 11200) (b : Bool)
    (hw : Index.Segment (Packed b A.size M) 0 n w)
    {i j : Nat} (hi : i < n) (hj : j < n) (hle : j ≤ i) :
    (TrackPower.Dense.lane w i j:Int) - Gram.code = gramTest b (transpose n A) i j := by
  have he := TrackPower.Dense.row_ok (rows:=w) (i:=i) (n:=i+1)
    (g:=entry b A.size M) (Index.atIndex hw i hi) j (Nat.lt_succ_of_le hle)
  simp only [entry,value_eq h hr b hi hj] at he
  rw [he.1]
  omega

theorem op {n r : Nat} {A : Chart} {M : Nat → Cols.Pair} {w : Nat → Nat}
    {p : Gram.Plan} (b : Bool) (h : Correct n A M) (hs : A.size = r)
    (hr : 0 < r ∧ r ≤ 11200)
    (hw : Index.Segment (Packed b r M) 0 n w)
    (hp : Gram.verify (tri w) n (2^46) (2^36) p = true) :
    opCheck b n A = true := by
  subst r
  apply Gram.replay_of_eq _ _ _ _ _ hp
  intro i hi j hj
  rw [Gram.decode,tri]
  by_cases hle : j ≤ i
  · rw [Nat.ble_eq_true_of_le hle,cond_true]
    exact lower h hr b hw hi hj hle
  · have hh : Nat.ble j i = false := by simp [← Bool.not_eq_true,hle]
    rw [hh,cond_false,symmetric b A hi hj]
    exact lower h hr b hw hj hi (by omega)

#print axioms op
end TrackMidpoint.Operator
