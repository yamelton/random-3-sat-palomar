module
public import TrackPower.Projection
import all TrackPower.Projection
@[expose] public section


/-! Blocked vectors for the two passes and the final dual. Error flags
are nonnegative integers. Zero flags certify that the signed biases
survived each truncated subtraction, with room in each digit. -/
namespace TrackPower.Window
open ThreeSat Packet Radar Linear TrackBatch TrackMidpoint TrackStability
set_option maxHeartbeats 1500000
set_option maxRecDepth 8192
set_option exponentiation.threshold 1024

def offset (k : ℕ) (u : Z) := Nat.sub (Nat.add (2^k) u.p) u.n
def loss (k : ℕ) (u : Z) :=
  Nat.add (Nat.sub u.n (Nat.add (2^k) u.p)) (Nat.sub u.p (Nat.add (2^k) u.n))

theorem offset_eq {k : ℕ} {u : Z} (h : loss k u = 0) :
    offset k u ≤ 2^(k+1) ∧ (offset k u : ℤ) = u.val+2^k := by
  change u.n-(2^k+u.p)+(u.p-(2^k+u.n)) = 0 at h
  change 2^k+u.p-u.n ≤ 2^(k+1) ∧ ((2^k+u.p-u.n : ℕ) : ℤ) = u.p-(u.n:ℤ)+2^k
  rw [pow_succ,show (2:ℤ)^k = ((2^k:ℕ):ℤ) by simp]
  omega

structure Tape where
  word : ℕ
  total : ℕ
  bad : ℕ
  deriving Inhabited, Repr

namespace Tape

def data (x : Tape) := Radix.Data.mk x.word x.total
def nil : Tape := ⟨0,0,0⟩
def one (x : Z) : Tape := ⟨offset 50 x,offset 50 x,loss 50 x⟩
def cat (n : ℕ) (x y : Tape) :=
  Tape.mk (Nat.add (Nat.shiftLeft x.word (Nat.mul 128 n)) y.word)
    (Nat.add x.total y.total) (Nat.add x.bad y.bad)

def Good (x : Tape) (f : ℕ → ℤ) (i n : ℕ) : Prop :=
  x.bad = 0 → Radix.Represents true 128 n (2^50) (2^51) x.data (fun j => f (i+j))

theorem empty (f : ℕ → ℤ) (i : ℕ) : Good nil f i 0 := by
  intro _
  refine ⟨fun _ => 0,?_,fun j hj => by omega⟩
  simp [nil,data,Radix.packed,Radix.backward]

theorem single {f : ℕ → ℤ} {i : ℕ} {z : Z} (h : z.val = f i) :
    Good (one z) f i 1 := by
  intro hb
  obtain ⟨ha,hc⟩ := offset_eq (k:=50) (u:=z) hb
  refine ⟨fun _ => offset 50 z,?_,?_⟩
  · rw [Radix.packed_one];rfl
  · intro j hj
    obtain rfl : j = 0 := by omega
    exact ⟨ha,by simpa using hc.trans (congrArg (· + (2:ℤ)^50) h)⟩

theorem Good.cat {x y : Tape} {f : ℕ → ℤ} {i m n : ℕ}
    (hx : x.Good f i m) (hy : y.Good f (i+m) n) :
    (cat n x y).Good f i (m+n) := by
  intro hb
  change x.bad + y.bad = 0 at hb
  obtain ⟨a,ha,ha'⟩ := hx (by omega)
  obtain ⟨b,hb,hb'⟩ := hy (by omega)
  let c := fun j => if j < m then a j else b (j-m)
  refine ⟨c,?_,?_⟩
  · rw [Radix.packed_add]
    have hl := Radix.packed_ext true 128 m (f:=c) (g:=a) (by intro j hj;simp [c,hj])
    have hr := Radix.packed_ext true 128 n (f:=fun j => c (m+j)) (g:=b)
      (by intro j _;simp [c])
    rw [hl,hr,← ha,← hb]
    rfl
  · intro j hj
    by_cases hj' : j < m
    · simpa only [c,if_pos hj'] using ha' j hj'
    · simpa only [c,if_neg hj',show i+m+(j-m) = i+j by omega] using hb' (j-m) (by omega)

def small (f : ℕ → Z) : ℕ → ℕ → Tape
  | 0,i => one (f i)
  | j+1,i => cat (2^j) (small f j i) (small f j (i+2^j))

theorem small_ok (f : ℕ → Z) (j i : ℕ) :
    Good (small f j i) (fun k => (f k).val) i (2^j) := by
  induction j generalizing i with
  | zero => exact single rfl
  | succ j ih =>
    rw [small,pow_succ,Nat.mul_two]
    exact (ih i).cat (ih _)

def make (f : ℕ → Z) : ℕ → ℕ → ℕ → Tape
  | 0,_,_ => nil
  | j+1,i,n =>
    if 2^j ≤ n then cat (n-2^j) (small f j i) (make f j (i+2^j) (n-2^j))
    else make f j i n

theorem make_ok (f : ℕ → Z) (j i n : ℕ) (hn : n < 2^j) :
    Good (make f j i n) (fun k => (f k).val) i n := by
  induction j generalizing i n with
  | zero =>
    have : n = 0 := by simpa using hn
    subst n
    exact empty _ _
  | succ j ih =>
    rw [make,pow_succ] at *
    split
    · rename_i h
      simpa only [Nat.add_sub_of_le h] using
        (small_ok f j i).cat (ih (i+2^j) (n-2^j) (by omega))
    · exact ih i n (by omega)

theorem wire (f : ℕ → Z) (g : ℕ → ℤ) (depth n : ℕ)
    (hn : n < 2^depth) (h : ∀ i < n, (f i).val = g i)
    (x : Radix.Data) (he : make f depth 0 n = ⟨x.word,x.total,0⟩) :
    Wire true 50 x (split n radix (tab n g)) := by
  have hc := make_ok f depth 0 n hn
  rw [he] at hc
  obtain ⟨u,hu,hw⟩ := hc rfl
  apply wire_tab
  refine ⟨u,hu,fun i hi => ?_⟩
  simpa only [Nat.zero_add,h i hi] using hw i hi

end Tape
end TrackPower.Window
