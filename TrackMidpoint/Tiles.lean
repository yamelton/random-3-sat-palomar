module
public import TrackMidpoint.Lanes
import all TrackMidpoint.Lanes
@[expose] public section


/-! A rectangle is a word of words. Multiplication forms each unsigned
outer product without mixing entries. -/
namespace TrackMidpoint.Lanes
open TrackBatch Radix TrackPower.Dense Finset
set_option maxHeartbeats 600000
set_option maxRecDepth 8192

theorem regroup (w m n : Nat) (f : Nat → Nat) :
    forward w (m*n) f =
      forward (w*m) n (fun i => forward w m fun j => f (m*i+j)) := by
  induction n with
  | zero => simp [forward]
  | succ n ih =>
    rw [Nat.mul_succ,append,ih]
    conv_rhs => rw [forward,sum_range_succ]
    rw [base,←pow_mul,←pow_mul,Nat.mul_assoc w m n]
    rfl

theorem slice {w m n : Nat} {f : Nat → Nat} (hf : ∀ i < m*n, f i < 2^w)
    {k : Nat} (hk : k < n) :
    digit (w*m) (forward w (m*n) f) k = forward w m (fun j => f (m*k+j)) := by
  rw [regroup]
  apply digit_forward _ _ hk
  intro i hi
  rw [pow_mul]
  apply upper
  intro j hj
  apply hf
  exact lt_of_lt_of_le (Nat.add_lt_add_left hj _)
    ((Nat.mul_succ m i) ▸ Nat.mul_le_mul_left m (Nat.succ_le_of_lt hi))

def rect (n m : Nat) (f : Nat → Nat → Nat) :=
  forward (128*m) n (fun i => forward 128 m (f i))

theorem rect_congr (n m : Nat) {f g : Nat → Nat → Nat}
    (h : ∀ i < n, ∀ j < m, f i j = g i j) :
    rect n m f = rect n m g :=
  congr _ _ fun i hi => congr _ _ (h i hi)

theorem rect_add (n m : Nat) (f g : Nat → Nat → Nat) :
    rect n m f + rect n m g = rect n m (fun i j => f i j + g i j) := by
  simp only [rect,add]

theorem rect_sum (n m r : Nat) (f : Nat → Nat → Nat → Nat) :
    ∑ k ∈ range r, rect n m (f k) = rect n m (fun i j => ∑ k ∈ range r, f k i j) := by
  unfold rect
  rw [sum]
  exact congr _ _ fun i _ => sum _ _ _ (fun k => f k i)

theorem outer (n m : Nat) (f g : Nat → Nat) :
    forward (128*m) n f * forward 128 m g = rect n m (fun i j => f i * g j) := by
  rw [Nat.mul_comm,scale]
  exact congr _ _ fun i _ => by rw [Nat.mul_comm,scale]

theorem rect_entry {n m : Nat} {f : Nat → Nat → Nat}
    (hf : ∀ i < n, ∀ j < m, f i j < 2^128)
    {i j : Nat} (hi : i < n) (hj : j < m) :
    digit 128 (digit (128*m) (rect n m f) i) j = f i j := by
  unfold rect
  have h : ∀ i < n, forward 128 m (f i) < 2^(128*m) := by
    intro k hk
    rw [pow_mul]
    exact upper (hf k hk)
  rw [digit_forward h i hi,digit_forward (hf i hi) j hj]

def bias (r : Nat) := Nat.add 170141183460469231731687303715884105728 (Nat.shiftLeft r 113)

def correct (n m r p x y : Nat) :=
  let u := ones (128*m) n
  let v := ones 128 m
  let positive := Nat.add p (Nat.mul (bias r) (Nat.mul u v))
  let negative := Nat.add (Nat.mul (Nat.shiftLeft u 47) y) (Nat.mul x (Nat.shiftLeft v 65))
  Nat.sub positive negative

theorem correct_eq {n m r : Nat} {p : Nat → Nat → Nat} {x y : Nat → Nat} (hm : 0 < m)
    (h : ∀ i < n, ∀ j < m, 2^47 * y j + 2^65 * x i ≤ p i j + bias r) :
    correct n m r (rect n m p) (forward (128*m) n x) (forward 128 m y) =
      rect n m (fun i j => p i j + bias r - (2^47 * y j + 2^65 * x i)) := by
  let u := ones (128*m) n
  let v := ones 128 m
  have hc : bias r * (u*v) = rect n m (fun _ _ => bias r) := by
    unfold u v
    rw [ones_eq (by positivity),ones_eq (by decide),← Nat.mul_assoc,scale (128*m) n,outer]
    simp
  have hx : forward (128*m) n x * (v <<< 65) =
      rect n m (fun i _ => 2^65 * x i) := by
    unfold v
    rw [ones_eq (by decide),Nat.shiftLeft_eq,Nat.mul_comm _ (2^65:Nat),scale,outer]
    simp [Nat.mul_comm]
  have hy : (u <<< 47)*forward 128 m y = rect n m (fun _ j => 2^47 * y j) := by
    unfold u
    rw [ones_eq (by positivity),Nat.shiftLeft_eq,Nat.mul_comm _ (2^47:Nat),scale (128*m) n,outer]
    simp
  change rect n m p + bias r*(u*v) - ((u <<< 47)*forward 128 m y +
    forward (128*m) n x*(v <<< 65)) = _
  rw [hc,hx,hy,rect_add,rect_add]
  apply Nat.sub_eq_of_eq_add
  rw [rect_add]
  exact rect_congr n m fun i hi j hj => (Nat.sub_add_cancel (h i hi j hj)).symm

#print axioms correct_eq
end TrackMidpoint.Lanes
