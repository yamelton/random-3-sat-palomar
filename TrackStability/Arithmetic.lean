module
public import Mathlib
@[expose] public section


/-!
Signed arithmetic for the kernel's natural-number primitives.
A pair p,n represents p−n, with either component allowed to be nonzero.
The correctness lemmas impose no size, sign, or nonzero-divisor requirements.
-/

namespace TrackStability

structure Z where
  p : ℕ
  n : ℕ

namespace Z

def pos (a : ℕ) : Z := ⟨a,0⟩
def int : ℤ → Z
  | .ofNat n => ⟨n,0⟩
  | .negSucc n => ⟨0,n+1⟩

def val (x : Z) : ℤ := x.p - (x.n : ℤ)
def mag (x : Z) := x.p-x.n + (x.n-x.p)
def minus (x : Z) := Z.mk x.n x.p
def add (x y : Z) := Z.mk (x.p + y.p) (x.n + y.n)
def mul (x y : Z) := Z.mk (x.p*y.p + x.n*y.n) (x.p*y.n + x.n*y.p)
def smul (x : Z) (m : ℕ) := Z.mk (x.p * m) (x.n * m)

/-- The negative part rounds up, making the decoded value round down. -/
def byNat (x : Z) (d : ℕ) :=
  Z.mk ((x.p-x.n)/d) ((x.n-x.p + (d-1))/d)

/-- m is one exactly when y is strictly negative. -/
def quot (x y : Z) :=
  let q := x.byNat y.mag
  let m := (y.n-y.p) / y.mag
  let k := 1 - m
  Z.mk (k*q.p+m*q.n) (k*q.n+m*q.p)

def check (x : Z) (r : ℕ) := Nat.ble (r+x.n) x.p

@[simp] theorem val_pos (a : ℕ) : (pos a).val = (a:ℤ) := by
  simp [val,pos]

@[simp] theorem val_int (a : ℤ) : (int a).val = a := by
  cases a <;> simp [int, val, Int.negSucc_eq]

@[simp] theorem val_minus (x : Z) : x.minus.val = -x.val := by
  simp [minus,val]

@[simp] theorem val_add (x y : Z) : (x.add y).val = x.val+y.val := by
  simp only [add,val,Int.natCast_add]
  ring

@[simp] theorem val_mul (x y : Z) : (x.mul y).val = x.val*y.val := by
  simp only [mul,val,Int.natCast_add,Int.natCast_mul]
  ring

@[simp] theorem val_smul (x : Z) (m : ℕ) : (x.smul m).val = x.val*m := by
  simp only [smul,val,Int.natCast_mul,sub_mul]

@[simp] theorem val_mag (x : Z) : (x.mag:ℤ) = |x.val| := by
  unfold mag val
  rcases le_total x.n x.p with h|h
  · rw [abs_of_nonneg (by omega)]
    omega
  · rw [abs_of_nonpos (by omega)]
    omega

@[simp] theorem val_byNat (x : Z) (d : ℕ) : (x.byNat d).val = x.val/d := by
  by_cases hd : d = 0
  · simp [hd,byNat,val]
  have h : 0 < d := Nat.pos_of_ne_zero hd
  rcases le_or_gt x.n x.p with hp|hp
  · have hn : (d-1)/d = 0 := Nat.div_eq_of_lt (by omega)
    simp only [byNat,val,Nat.sub_eq_zero_of_le hp,zero_add,hn,Int.natCast_zero,
      sub_zero,Int.natCast_ediv,Int.natCast_sub hp]
  · obtain ⟨k,hk⟩ : ∃ k : ℕ, x.n-x.p = k+1 := ⟨x.n-x.p-1, by omega⟩
    have hv : x.val = Int.negSucc k := by
      rw [val,Int.negSucc_eq]
      omega
    rw [hv,Int.negSucc_ediv k (by omega)]
    simp only [byNat,val,Nat.sub_eq_zero_of_le hp.le,hk,
      show k+1+(d-1) = k+d by omega, Nat.add_div_right k h,
      Nat.zero_div,Int.natCast_zero,zero_sub,Int.natCast_add,Int.natCast_one]
    rfl

@[simp] theorem val_quot (x y : Z) : (x.quot y).val = x.val/y.val := by
  rcases le_or_gt y.n y.p with h|h
  · have hm : (y.n-y.p) / y.mag = 0 := by
      simp [Nat.sub_eq_zero_of_le h]
    have he : x.quot y = x.byNat y.mag := by
      simp [quot,hm]
    have hs : 0 ≤ y.val := by unfold val; omega
    rw [he,val_byNat,val_mag,abs_of_nonneg hs]
  · have hm : (y.n-y.p) / y.mag = 1 := by
      simp only [mag,Nat.sub_eq_zero_of_le h.le,zero_add]
      exact Nat.div_self (by omega)
    have he : x.quot y = (x.byNat y.mag).minus := by
      simp [quot,hm,minus]
    have hs : y.val ≤ 0 := by unfold val; omega
    rw [he,val_minus,val_byNat,val_mag,abs_of_nonpos hs,Int.ediv_neg,neg_neg]

theorem check_iff (x : Z) (r : ℕ) : x.check r = true ↔ (r:ℤ) ≤ x.val := by
  rw [check,Nat.ble_eq,val]
  omega

end Z

end TrackStability
