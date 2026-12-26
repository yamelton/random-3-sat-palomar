module
public import TrackBatch.Lanes
import all TrackBatch.Lanes
public import TrackBatch.Index
import all TrackBatch.Index
@[expose] public section

/-!
For a fixed matrix A and varying signed vector u-v, the sum of the
squared coordinates of A(u-v) can be checked using just three evaluations
of the bilinear form associated to AᵀA. Pack the columns of AᵀA before
doing the variable work. All coefficients are nonnegative until the final
subtraction. The 320-bit spacing is checked against the maximum dimensions.
-/
namespace TrackMidpoint.Energy
open TrackBatch Radix Finset
set_option maxHeartbeats 600000
set_option maxRecDepth 8192
set_option exponentiation.threshold 2048

abbrev Vec := Nat → Nat

def fold (n : Nat) (f : Vec) : Nat :=
  Nat.rec (motive := fun _ => Nat) 0 (fun i s => Nat.add s (f i)) n

theorem fold_eq (n : Nat) (f : Vec) : fold n f = ∑ i ∈ range n, f i := by
  induction n with
  | zero => simp [fold]
  | succ n ih =>
    rw [sum_range_succ,← ih]
    rfl

def wide (n : Nat) (x : Vec) := fold n fun i => Nat.shiftLeft (x i) (Nat.mul 320 i)
def reverse (n : Nat) (x : Vec) :=
  fold n fun i => Nat.shiftLeft (x i) (Nat.mul 320 (Nat.sub (Nat.sub n 1) i))

theorem wide_eq (n : Nat) (x : Vec) : wide n x = forward 320 n x := by
  rw [wide,fold_eq]
  exact sum_congr rfl fun i _ => by
    change x i <<< (320*i) = x i * base 320 ^ i
    rw [Nat.shiftLeft_eq,pow_mul]
    rfl

theorem reverse_eq (n : Nat) (x : Vec) : reverse n x = backward 320 n x := by
  rw [reverse,fold_eq]
  exact sum_congr rfl fun i _ => by
    change x i <<< (320*(n-1-i)) = x i * base 320 ^ (n-1-i)
    rw [Nat.shiftLeft_eq,pow_mul]
    rfl

def dot (n : Nat) (x u : Vec) := ∑ i ∈ range n, x i * u i
def Valid (n a : Nat) (x : Vec) := ∀ i < n, x i ≤ a
def Space (n : Nat) (xs : List Vec) := ∀ x ∈ xs, Valid n (2^56) x

def packed (n : Nat) (xs : List Vec) := xs.map (wide n)

def column (ws : List Nat) (i : Nat) :=
  ws.foldr (fun w z => Nat.add (Nat.mul (Lanes.lane 320 w i) w) z) 0

def applyCols (n : Nat) (m u : Vec) := fold n fun i => Nat.mul (m i) (u i)

def linear (n : Nat) (xs : List Vec) (u : Vec) (j : Nat) :=
  (xs.map fun x => dot n x u * x j).sum

theorem apply_eq {n : Nat} {xs : List Vec} (h : Space n xs) (u : Vec) :
    applyCols n (column (packed n xs)) u = forward 320 n (linear n xs u) := by
  rw [applyCols,fold_eq]
  change (∑ i ∈ range n, column (packed n xs) i * u i) = _
  induction xs with
  | nil => simp [packed,column,linear,forward]
  | cons x xs ih =>
    have hv := h x (List.mem_cons_self ..)
    have ht : Space n xs := fun y hy => h _ (List.mem_cons_of_mem _ hy)
    have e (i : Nat) (hi : i < n) :
        column (packed n (x::xs)) i = x i * forward 320 n x + column (packed n xs) i := by
      change Lanes.lane 320 (wide n x) i * wide n x + column (packed n xs) i = _
      rw [wide_eq,Lanes.lane_forward (fun j hj => lt_of_le_of_lt (hv _ hj) (by decide)) i hi]
    have r (i : Nat) (hi : i ∈ range n) :
        column (packed n (x::xs)) i * u i =
          x i * u i * forward 320 n x + column (packed n xs) i * u i := by
      rw [e i (mem_range.mp hi),add_mul,mul_right_comm]
    rw [sum_congr rfl r,sum_add_distrib,← sum_mul,ih ht,Lanes.mul,Lanes.add]
    apply Lanes.forward_congr
    intro i _
    simp [dot,linear]

theorem dot_bound {n : Nat} {x u : Vec} (hn : n ≤ 169)
    (hx : Valid n (2^56) x) (hu : Valid n (2^71) u) : dot n x u ≤ 169*(2^56*2^71) := by
  calc
    _ ≤ ∑ _i ∈ range n, 2^56*2^71 :=
      sum_le_sum fun i hi => Nat.mul_le_mul (hx i (mem_range.mp hi)) (hu i (mem_range.mp hi))
    _ = n*(2^56*2^71) := by simp
    _ ≤ _ := Nat.mul_le_mul_right _ hn

def maxDigit := 11200*(169*(2^56*2^71)*2^56)

theorem linear_bound {n : Nat} {xs : List Vec} {u : Vec} (hn : n ≤ 169)
    (h : Space n xs) (hl : xs.length ≤ 11200) (hu : Valid n (2^71) u) :
    Valid n maxDigit (linear n xs u) := by
  intro i hi
  suffices linear n xs u i ≤ xs.length * (169*(2^56*2^71)*2^56) from
    this.trans (Nat.mul_le_mul_right _ hl)
  clear hl
  induction xs with
  | nil => simp [linear]
  | cons x xs ih =>
    have hx := h x (List.mem_cons_self ..)
    have ht := ih (fun y hy => h y (List.mem_cons_of_mem _ hy))
    rw [List.length_cons,Nat.succ_mul,add_comm]
    exact Nat.add_le_add (Nat.mul_le_mul (dot_bound hn hx hu) (hx i hi)) ht

def form (n : Nat) (m u v : Vec) := raw 320 n (applyCols n m u) (reverse n v)

def Correct (n : Nat) (xs : List Vec) (m : Vec) :=
  Index.Segment (fun i w => w = column (packed n xs) i) 0 n m

theorem form_eq {n : Nat} {xs : List Vec} {m u v : Vec} (hm : Correct n xs m)
    (hp : 0 < n) (hn : n ≤ 169) (h : Space n xs) (hl : xs.length ≤ 11200)
    (hu : Valid n (2^71) u) (hv : Valid n (2^71) v) :
    form n m u v = (xs.map fun x => dot n x u * dot n x v).sum := by
  have he : applyCols n m u = applyCols n (column (packed n xs)) u := by
    rw [applyCols,applyCols,fold_eq,fold_eq]
    exact sum_congr rfl fun i hi => congrArg (fun w => Nat.mul w (u i))
      (Index.atIndex hm i (mem_range.mp hi))
  rw [form,he,apply_eq h,reverse_eq,raw_eq hp _ (linear_bound hn h hl hu) hv]
  · clear hm he h hl
    induction xs with
    | nil => simp [linear]
    | cons x xs ih =>
      have e (i : Nat) : linear n (x::xs) u i = dot n x u * x i + linear n xs u i := by
        simp [linear]
      simp only [e,add_mul,mul_assoc,sum_add_distrib,← mul_sum,ih,List.map_cons,List.sum_cons]
      rfl
  · exact lt_of_le_of_lt (Nat.mul_le_mul_right _ (Nat.mul_le_mul hn hn)) (by decide)

def square (n : Nat) (u v x : Vec) : Int := ((dot n x u : Int) - dot n x v)^2

def energy (n : Nat) (m u v : Vec) :=
  Nat.sub (Nat.add (form n m u u) (form n m v v)) (Nat.mul 2 (form n m u v))

private theorem expandSquares (n : Nat) (u v : Vec) (xs : List Vec) :
    (((xs.map fun x => dot n x u * dot n x u).sum +
      (xs.map fun x => dot n x v * dot n x v).sum : Nat) : Int) -
      ((2 * (xs.map fun x => dot n x u * dot n x v).sum : Nat) : Int) =
    (xs.map (square n u v)).sum := by
  induction xs with
  | nil => simp
  | cons x xs ih =>
    simp only [List.map_cons,List.sum_cons,← ih,square]
    push_cast
    ring

private theorem squares_nonneg (n : Nat) (u v : Vec) (xs : List Vec) :
    0 ≤ (xs.map (square n u v)).sum := by
  induction xs with
  | nil => simp
  | cons x xs ih =>
    rw [List.map_cons,List.sum_cons]
    exact add_nonneg (sq_nonneg _) ih

theorem energy_eq {n : Nat} {xs : List Vec} {m u v : Vec} (hm : Correct n xs m)
    (hp : 0 < n) (hn : n ≤ 169) (h : Space n xs) (hl : xs.length ≤ 11200)
    (hu : Valid n (2^71) u) (hv : Valid n (2^71) v) :
    (energy n m u v : Int) = (xs.map (square n u v)).sum := by
  change (((form n m u u + form n m v v - 2*form n m u v : Nat) : Int)) = _
  rw [form_eq hm hp hn h hl hu hu,form_eq hm hp hn h hl hv hv,form_eq hm hp hn h hl hu hv]
  have he := expandSquares n u v xs
  have hp := squares_nonneg n u v xs
  rw [← he] at hp
  rw [Int.natCast_sub (Int.ofNat_le.mp (sub_nonneg.mp hp))]
  exact he

#print axioms energy_eq
end TrackMidpoint.Energy
