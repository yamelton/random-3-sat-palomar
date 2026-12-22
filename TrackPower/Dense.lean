module
public import Mathlib.Data.Nat.Bitwise
public import Mathlib.Tactic
@[expose] public section


/-! Compact rows of bounded natural numbers, low column first.
The multiplication application uses 64-bit digits. The extraction
and correctness lemmas apply at any width. -/
namespace TrackPower.Dense

def digit (w z i : ℕ) :=
  Nat.land (Nat.shiftRight z (Nat.mul w i)) (Nat.sub (Nat.pow 2 w) 1)

def lane (rows : ℕ → ℕ) (i j : ℕ) := digit 64 (rows i) j

def push (w x z : ℕ) := Nat.add x (Nat.shiftLeft z w)
def fits (w x : ℕ) := Nat.ble x (Nat.sub (Nat.pow 2 w) 1)

def word (w : ℕ) : List ℕ → ℕ
  | [] => 0
  | x::xs => push w x (word w xs)

theorem fits_iff {w x : ℕ} : fits w x = true ↔ x < 2^w := by
  change Nat.ble x (2^w-1) = true ↔ _
  rw [Nat.ble_eq]
  have h := Nat.pow_pos (a:=2) (n:=w) (by decide)
  omega

theorem digit_eq (w z i : ℕ) : digit w z i = z / (2^w)^i % (2^w) := by
  change ((z >>> (w*i)) &&& (2^w-1)) = _
  rw [Nat.and_two_pow_sub_one_eq_mod,Nat.shiftRight_eq_div_pow,pow_mul]

theorem push_eq (w x z : ℕ) : push w x z = x + z * 2^w := by
  change x + (z <<< w) = _
  rw [Nat.shiftLeft_eq]

theorem first {w x : ℕ} (h : x < 2^w) (z : ℕ) :
    digit w (push w x z) 0 = x := by
  rw [digit_eq,push_eq,pow_zero,Nat.div_one,Nat.add_mul_mod_self_right,Nat.mod_eq_of_lt h]

theorem rest {w x : ℕ} (h : x < 2^w) (z i : ℕ) :
    digit w (push w x z) (i+1) = digit w z i := by
  rw [digit_eq,digit_eq,push_eq,pow_succ',← Nat.div_div_eq_div_mul,
    Nat.add_mul_div_right _ _ (by positivity),Nat.div_eq_of_lt h,Nat.zero_add]

theorem unpack {w : ℕ} {v : List ℕ} (h : v.all (fits w) = true)
    (j : ℕ) (hj : j < v.length) : digit w (word w v) j = v[j] := by
  induction v generalizing j with
  | nil => simp at hj
  | cons x v ih =>
    rw [List.all_cons,Bool.and_eq_true,fits_iff] at h
    cases j with
    | zero => exact first h.1 _
    | succ j => rw [word,rest h.1,List.getElem_cons_succ];exact ih h.2 j (by simpa using hj)

def assemble (w : ℕ) (f : ℕ → ℕ) : ℕ → ℕ → ℕ × Bool
  | 0,_ => (0,true)
  | n+1,i =>
    let q := f i
    let r := assemble w f n (i+1)
    (push w q r.1, fits w q && Nat.ble 1 q && r.2)

theorem extract {w n i : ℕ} {f : ℕ → ℕ} (h : (assemble w f n i).2 = true)
    (j : ℕ) (hj : j < n) :
    digit w (assemble w f n i).1 j = f (i+j) := by
  induction n generalizing i j with
  | zero => omega
  | succ n ih =>
    simp only [assemble,Bool.and_eq_true,fits_iff] at h
    cases j with
    | zero => exact first h.1.1 _
    | succ j =>
      simp only [assemble,rest h.1.1]
      rw [ih h.2 j (by omega),show i+1+j = i+(j+1) by omega]

theorem lane_eq {rows : ℕ → ℕ} {g : ℕ → ℕ → ℕ} {i n : ℕ}
    (h : assemble 64 (g i) n 0 = (rows i,true)) (j : ℕ) (hj : j < n) :
    lane rows i j = g i j := by
  have he := extract (w:=64) (n:=n) (i:=0) (f:=g i) (by rw [h]) j hj
  simpa only [lane,h,Nat.zero_add] using he

theorem bounds {w n i : ℕ} {f : ℕ → ℕ} (h : (assemble w f n i).2 = true)
    (j : ℕ) (hj : j < n) :
    0 < f (i+j) ∧ f (i+j) < 2^w := by
  induction n generalizing i j with
  | zero => omega
  | succ n ih =>
    simp only [assemble,Bool.and_eq_true,fits_iff,Nat.ble_eq] at h
    cases j with
    | zero => exact ⟨h.1.2,h.1.1⟩
    | succ j => rw [show i+(j+1) = i+1+j by omega];exact ih h.2 j (by omega)

theorem row_ok {rows : ℕ → ℕ} {g : ℕ → ℕ → ℕ} {i n : ℕ}
    (h : assemble 64 (g i) n 0 = (rows i,true)) (j : ℕ) (hj : j < n) :
    lane rows i j = g i j ∧ 0 < g i j ∧ g i j < 2^64 := by
  refine ⟨lane_eq h j hj,?_⟩
  have he := bounds (w:=64) (n:=n) (i:=0) (f:=g i) (by rw [h]) j hj
  simpa only [Nat.zero_add] using he

end TrackPower.Dense
