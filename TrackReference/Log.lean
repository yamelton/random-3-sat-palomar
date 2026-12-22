module
public import ThreeSat.Reference.GapData
import all ThreeSat.Reference.GapData
@[expose] public section


/-! Natural arithmetic version of the exact 34-term fixed-point log.
The recurrence and each division agree individually. A nine-comparison
search computes floor(log₂ x) on the required range. -/

namespace TrackReference
open ThreeSat ThreeSat.FixedLog

def findLog (x : ℕ) : ℕ → ℕ → ℕ :=
  Nat.rec (fun b => b) (fun n ih b =>
    let t := Nat.add b (Nat.pow 2 n)
    ih (Bool.rec (motive := fun _ => Nat) b t (Nat.ble (Nat.pow 2 t) x)))

theorem findLog_eq (x : ℕ) (hx : x ≠ 0) (n b : ℕ)
    (lo : b ≤ x.log2) (hi : x.log2 < b + 2^n) : findLog x n b = x.log2 := by
  induction n generalizing b with
  | zero =>
    change b = _
    rw [pow_zero] at hi
    omega
  | succ n ih =>
    rw [pow_succ] at hi
    change findLog x n (Bool.rec (motive := fun _ => Nat) b (b + 2^n)
      (Nat.ble (2^(b+2^n)) x)) = x.log2
    cases h : Nat.ble (2^(b+2^n)) x with
    | false =>
      have hh : ¬(b+2^n ≤ x.log2) := by
        rw [Nat.le_log2 hx, ← Nat.ble_eq, h]
        decide
      exact ih b lo (by omega)
    | true =>
      rw [Nat.ble_eq, ← Nat.le_log2 hx] at h
      exact ih (b+2^n) h (by omega)

def logShift (e x : ℕ) := Nat.sub e (Nat.succ (findLog x 9 0))

theorem logShift_eq {e x : ℕ} (he : e < 512) (hx : 0 < x) (hd : x ≤ 2^e) :
    shift e x = logShift e x := by
  have hh : x.log2 < 0 + 2^9 :=
    (Nat.log2_lt hx.ne').mpr (lt_of_le_of_lt hd (Nat.pow_lt_pow_right (by decide) he))
  unfold shift logShift
  rw [Int.natAbs_natCast,findLog_eq x hx.ne' _ _ (by omega) hh]
  rfl

theorem shift_bound {e x : ℕ} (he : e < 512) (hx : 0 < x) (hd : x ≤ 2^e) :
    x * 2^(logShift e x) ≤ 2^e := by
  rw [← logShift_eq he hx hd,shift,Int.natAbs_natCast]
  rcases le_total e (x.log2+1) with h|h
  · rw [Nat.sub_eq_zero_of_le h,pow_zero,mul_one]
    exact hd
  calc
    _ ≤ 2^(x.log2+1)*2^(e-(x.log2+1)) :=
      Nat.mul_le_mul_right _ (Nat.lt_log2_self.le)
    _ = _ := by rw [← Nat.pow_add,Nat.add_sub_of_le h]

def seriesSum (a b : ℕ) : ℕ → ℕ → ℕ → ℕ :=
  Nat.rec (fun _ _ => 0)
    (fun _ ih r j =>
      Nat.add (Nat.div r j) (ih (Nat.div (Nat.mul r a) b) (Nat.add j 2)))

theorem seriesSum_eq (a b n t j : ℕ)
    (h : (series a b j).1 = (t:ℤ)) :
    (series a b (j+n)).2 = (series a b j).2 +
      (seriesSum (a*a) (b*b) n t (2*j+1):ℤ) := by
  induction n generalizing j t with
  | zero =>
    change _ = _ + ((0:ℕ):ℤ)
    simp
  | succ n ih =>
    have hn : (series a b (j+1)).1 = ((t*(a*a)/(b*b):ℕ):ℤ) := by
      rw [series,h,Int.natCast_ediv,Int.natCast_mul,Int.natCast_mul,Int.natCast_mul]
    rw [show j+(n+1)=j+1+n by omega,ih _ _ hn,show 2*(j+1)+1=2*j+1+2 by omega]
    change (series a b (j+1)).2 + _ = (series a b j).2 +
      ((t/(2*j+1) + seriesSum (a*a) (b*b) n (t*(a*a)/(b*b)) (2*j+1+2) : ℕ) : ℤ)
    rw [Int.natCast_add,← add_assoc,series,h,Int.natCast_ediv]
    push_cast
    rfl

def halfNat (x d : ℕ) :=
  let a := Nat.sub d x
  let b := Nat.add d x
  seriesSum (Nat.mul a a) (Nat.mul b b) 34
    (Nat.div (Nat.mul 20000000000000000000000000000000000 a) b) 1

theorem halfNat_eq (x d : ℕ) (h : x ≤ d) :
    halfLog x d = (halfNat x d : ℤ) := by
  let a := d-x
  let b := d+x
  have h0 : (series a b 0).1 = ((2*10^34*a/b : ℕ):ℤ) := by
    rw [series,prec,Int.natCast_ediv]
    push_cast
    rfl
  unfold halfLog
  rw [← Int.natCast_sub h,← Int.natCast_add]
  have h1 := seriesSum_eq a b 34 _ 0 h0
  rw [show (series a b 0).2 = 0 by rfl,zero_add] at h1
  rw [Int.zero_add] at h1
  exact h1

def fixedNat (e x : ℕ) :=
  let k := logShift e x
  Nat.add (Nat.mul k (halfNat 1 2)) (halfNat (Nat.mul x (Nat.pow 2 k)) (Nat.pow 2 e))

theorem fixedNat_eq {e x : ℕ} (he : e < 512) (hx : 0 < x) (hd : x ≤ 2^e) :
    fixed e x = (fixedNat e x:ℤ) := by
  unfold fixed fixedNat ln2
  rw [logShift_eq he hx hd]
  change ((logShift e x:ℕ):ℤ) * halfLog (1:ℕ) (2:ℕ) +
    halfLog ((x:ℤ)*2^logShift e x) (2^e) =
    ((logShift e x * halfNat 1 2 + halfNat (x*2^logShift e x) (2^e):ℕ):ℤ)
  rw [Int.natCast_add,Int.natCast_mul,halfNat_eq 1 2 (by decide),
    ← halfNat_eq _ _ (shift_bound he hx hd)]
  push_cast
  rfl

end TrackReference
