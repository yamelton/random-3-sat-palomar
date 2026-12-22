module
public import SPAnalysis.OrbitPackedSum
import all SPAnalysis.OrbitPackedSum
public import SPAnalysis.OrbitDigits
import all SPAnalysis.OrbitDigits
public import TrackPanels.Family
import all TrackPanels.Family
@[expose] public section


/-! Exact signed arithmetic using pairs of naturals. The executable definitions
only use the primitive natural operations on the path through the kernel. -/
namespace OrbitPanel
open SPA SPA.Global

set_option maxHeartbeats 600000
set_option maxRecDepth 8192

def mask (b : ℕ) := Nat.sub (Nat.pow 2 b) 1
def lane (b p i : ℕ) := Nat.land (Nat.shiftRight p (Nat.mul b i)) (mask b)
def up (n b : ℕ) := Nat.shiftRight (Nat.add n (mask b)) b
def high (x y : ℕ) := Nat.add x (Nat.sub y x)
def low (x y : ℕ) := Nat.sub x (Nat.sub x y)
def yes (p : Bool) (x y : ℕ) := bif p then x else y

@[simp] theorem high_eq (x y : ℕ) : high x y = max x y := by
  change x+(y-x)=max x y
  omega

@[simp] theorem low_eq (x y : ℕ) : low x y = min x y := by
  change x-(x-y)=min x y
  omega

theorem mask_eq (b : ℕ) : mask b = 2^b-1 := rfl
theorem lane_eq (b p i : ℕ) : lane b p i = (p >>> (b*i)) &&& (2^b-1) := rfl
theorem up_eq (n b : ℕ) : up n b = (n+(2^b-1)) >>> b := rfl

theorem lane_digit (b p i : ℕ) : lane b p i = PackedMap.lane (2^b) p i := by
  rw [lane_eq,Nat.and_two_pow_sub_one_eq_mod,Nat.shiftRight_eq_div_pow,pow_mul]
  rfl

theorem lane_small (b p i : ℕ) : lane b p i < 2^b := by
  rw [lane_digit,PackedMap.lane]
  exact Nat.mod_lt _ (by positivity)

@[simp] theorem cast_up (n b : ℕ) : (up n b:ℤ) = ceilShift n b := by
  unfold ceilShift
  rw [up_eq]
  have h : 0 < 2^b := by positivity
  cases n with
  | zero =>
    simp [Nat.shiftRight_eq_div_pow,Nat.div_eq_of_lt (by omega : 2^b-1<2^b)]
  | succ n =>
    rw [show n+1+(2^b-1)=n+2^b by omega,Nat.shiftRight_eq_div_pow,Nat.add_div_right n h,
      show -((↑(n+1:ℕ)):ℤ) = Int.negSucc n by omega,Int.negSucc_shiftRight,Int.negSucc_eq,
      Nat.shiftRight_eq_div_pow,neg_neg]
    simp

@[simp] theorem up_zero (b : ℕ) : up 0 b = 0 := by
  rw [up_eq,Nat.zero_add,Nat.shiftRight_eq_div_pow]
  exact Nat.div_eq_of_lt (Nat.sub_lt (by positivity) (by decide))

structure Z where
  p : ℕ
  n : ℕ
  deriving Inhabited, Repr

namespace Z

def val (x : Z) := (x.p:ℤ) - x.n
def pos (n : ℕ) : Z := ⟨n,0⟩
def neg (x : Z) : Z := ⟨x.n,x.p⟩
def add (x y : Z) : Z := ⟨Nat.add x.p y.p,Nat.add x.n y.n⟩
def sub (x y : Z) : Z := ⟨Nat.add x.p y.n,Nat.add x.n y.p⟩
def subN (x : Z) (n : ℕ) : Z := ⟨x.p,Nat.add x.n n⟩
def addN (x : Z) (n : ℕ) : Z := ⟨Nat.add x.p n,x.n⟩
def times (x : Z) (n : ℕ) : Z := ⟨Nat.mul x.p n,Nat.mul x.n n⟩
def mul (x y : Z) : Z :=
  ⟨Nat.add (Nat.mul x.p y.p) (Nat.mul x.n y.n),
   Nat.add (Nat.mul x.p y.n) (Nat.mul x.n y.p)⟩
def ge0 (x : Z) := Nat.ble x.n x.p
def le (x y : Z) := Nat.ble (Nat.add x.p y.n) (Nat.add y.p x.n)
def lt (x y : Z) := !(le y x)
def nat (x : Z) := Nat.sub x.p x.n
def debt (x : Z) := Nat.sub x.n x.p
def mag (x : Z) := Nat.add x.nat x.debt
def upper (x y : Z) := x.addN (y.sub x).nat
def lower (x y : Z) := x.subN (x.sub y).nat
def floor (x : Z) (b : ℕ) : Z := ⟨Nat.shiftRight x.nat b,up x.debt b⟩
def ceil (x : Z) (b : ℕ) : Z := ⟨up x.nat b,Nat.shiftRight x.debt b⟩
def signed (p : Bool) (x : ℕ) : Z := bif p then ⟨x,0⟩ else ⟨0,x⟩
def reprInt (x : ℤ) := (⟨x.toNat,(-x).toNat⟩ : Z)
def tidy (x : Z) := (⟨x.nat,x.debt⟩ : Z)

@[simp] theorem val_mk (p n : ℕ) : val ⟨p,n⟩ = (p:ℤ)-n := rfl
@[simp] theorem val_pos (n : ℕ) : (pos n).val=n := by simp [pos]
@[simp] theorem val_neg (x : Z) : x.neg.val= -x.val := by simp [neg,val]
@[simp] theorem val_add (x y : Z) : (x.add y).val=x.val+y.val := by
  change ((↑(x.p+y.p:ℕ)):ℤ) - ↑(x.n+y.n:ℕ) = _
  unfold val
  omega
@[simp] theorem val_sub (x y : Z) : (x.sub y).val=x.val-y.val := by
  change ((↑(x.p+y.n:ℕ)):ℤ) - ↑(x.n+y.p:ℕ) = _
  unfold val
  omega
@[simp] theorem val_subN (x : Z) (n : ℕ) : (x.subN n).val=x.val-n := by
  change (x.p:ℤ) - ↑(x.n+n:ℕ) = _
  unfold val
  omega
@[simp] theorem val_addN (x : Z) (n : ℕ) : (x.addN n).val=x.val+n := by
  change ((↑(x.p+n:ℕ)):ℤ) - x.n = _
  unfold val
  omega
@[simp] theorem val_times (x : Z) (n : ℕ) : (x.times n).val=x.val*n := by
  change ((↑(x.p*n:ℕ)):ℤ) - ↑(x.n*n:ℕ) = _
  simp [val,sub_mul]
@[simp] theorem val_mul (x y : Z) : (x.mul y).val=x.val*y.val := by
  change ((↑(x.p*y.p + x.n*y.n:ℕ)):ℤ) - ↑(x.p*y.n + x.n*y.p:ℕ) = _
  simp [val]
  ring

@[simp] theorem ge0_true (x : Z) : x.ge0=true ↔ 0≤x.val := by
  rw [ge0,Nat.ble_eq,val]
  omega
@[simp] theorem le_true (x y : Z) : x.le y=true ↔ x.val≤y.val := by
  rw [le,Nat.ble_eq,val,val]
  change x.p+y.n ≤ y.p+x.n ↔ _
  omega
@[simp] theorem lt_true (x y : Z) : x.lt y=true ↔ x.val<y.val := by
  simp [lt,← Bool.not_eq_true]

@[simp] theorem nat_eq (x : Z) : x.nat=x.val.toNat := by
  change x.p-x.n=_
  unfold val
  omega
@[simp] theorem debt_eq (x : Z) : x.debt=(-x.val).toNat := by
  change x.n-x.p=_
  unfold val
  omega
@[simp] theorem mag_eq (x : Z) : x.mag=x.val.natAbs := by
  change x.nat+x.debt=_
  rw [nat_eq,debt_eq]
  omega
@[simp] theorem val_upper (x y : Z) : (x.upper y).val=max x.val y.val := by
  rw [upper,val_addN,nat_eq,val_sub]
  omega
@[simp] theorem val_lower (x y : Z) : (x.lower y).val=min x.val y.val := by
  rw [lower,val_subN,nat_eq,val_sub]
  omega
@[simp] theorem val_floor (x : Z) (b : ℕ) : (x.floor b).val=floorShift x.val b := by
  change ((↑(x.nat >>> b)):ℤ) - ↑(up x.debt b) = _
  rw [nat_eq,debt_eq]
  by_cases h : 0≤x.val
  · rw [show (-x.val).toNat = 0 by omega,up_zero,Int.ofNat_zero,sub_zero,
      Int.natCast_shiftRight,Int.toNat_of_nonneg h]
    rfl
  · rw [show x.val.toNat = 0 by omega,cast_up,Int.toNat_of_nonneg (by omega : 0≤ -x.val)]
    simp [ceilShift,floorShift]
@[simp] theorem val_ceil (x : Z) (b : ℕ) : (x.ceil b).val=ceilShift x.val b := by
  have eq : x.ceil b = (x.neg.floor b).neg := rfl
  rw [eq,val_neg,val_floor,val_neg]
  rfl

@[simp] theorem val_reprInt (x : ℤ) : (reprInt x).val=x := by
  rw [reprInt,val_mk]
  omega
@[simp] theorem val_tidy (x : Z) : x.tidy.val=x.val := by
  rw [tidy,val_mk,nat_eq,debt_eq]
  omega

end Z

/-- Prefix iteration with direct numeric reduction at a closed length. -/
def iter {α : Type} (n : ℕ) (init : α) (step : ℕ → α → α) : α :=
  Nat.rec (motive:=fun _ => α) init step n

theorem iter_zero {α : Type} (init : α) (step : ℕ → α → α) : iter 0 init step = init := rfl
theorem iter_succ {α : Type} (n : ℕ) (init : α) (step : ℕ → α → α) :
    iter (n+1) init step = step n (iter n init step) := rfl

def all (n : ℕ) (p : ℕ → Bool) := iter n true fun i x => x && p i

theorem all_iff {n : ℕ} {p : ℕ → Bool} : all n p = true ↔ ∀ i<n,p i=true := by
  induction n with
  | zero => simp [all,iter_zero]
  | succ n ih =>
    rw [all,iter_succ,Bool.and_eq_true]
    change (all n p = true ∧ p n=true) ↔ _
    rw [ih]
    constructor
    · rintro ⟨h,u⟩ i hi
      rcases Nat.lt_succ_iff_lt_or_eq.mp hi with lt|rfl
      · exact h i lt
      · exact u
    · intro h
      exact ⟨fun i hi => h i (by omega),h n (by omega)⟩

end OrbitPanel
