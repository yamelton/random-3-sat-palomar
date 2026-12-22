module
public import TrackPower.Ball
import all TrackPower.Ball
@[expose] public section


/-!
Test all powers via a binary tree. Every node has exponent k, with
children 2k and 2k+1. The published recursive squaring rule inserts
the square of one even in the calculation of the first power.
-/
namespace TrackTint
open ThreeSat.Enclosure TrackPower TrackStability

structure C where
  re : B
  im : B

namespace C

def val (z : C) : CBox := ⟨z.re.val,z.im.val⟩
def one : C := ⟨B.one,B.zero⟩
def zero : C := ⟨B.zero,B.zero⟩
def add (z w : C) := C.mk (z.re.add w.re) (z.im.add w.im)
def mul (z w : C) :=
  C.mk ((z.re.mul w.re).sub (z.im.mul w.im))
    ((z.im.mul w.re).add (z.re.mul w.im))
def div (z : C) (k : ℕ) := C.mk (z.re.div k) (z.im.div k)
def grow (z : C) (k : ℕ) := C.mk (z.re.grow k) (z.im.grow k)

def series (z : C) : ℕ → C × C
  | 0 => (one,zero)
  | j+1 =>
    let a := series z j
    ((a.1.mul z).div (j+1),a.2.add a.1)

def square (z : C) : ℕ → C
  | 0 => z
  | j+1 =>
    let t := square z j
    t.mul t

def evalExp (z : C) :=
  let v := z.div (2^26)
  square ((series v 20).2.grow 1) 26

@[simp] theorem val_zero : zero.val = 0 := by
  simp only [zero,val,B.val_zero]
  rfl
@[simp] theorem val_one : one.val = 1 := by
  simp only [one,val,B.val_one,B.val_zero]
  rfl
@[simp] theorem val_add (z w : C) : (z.add w).val = z.val+w.val := by
  simp only [add,val,B.val_add]
  rfl
@[simp] theorem val_mul (z w : C) : (z.mul w).val = z.val*w.val := by
  simp only [mul,val,B.val_add,B.val_sub,B.val_mul]
  rfl
@[simp] theorem val_div (z : C) (k : ℕ) : (z.div k).val = z.val.div k := by
  simp only [div,val,B.val_div,CBox.div]
@[simp] theorem val_grow (z : C) (k : ℕ) : (z.grow k).val = z.val.grow k := by
  simp only [grow,val,B.val_grow,CBox.grow]

theorem val_series (z : C) (k : ℕ) :
    (z.series k).1.val = (z.val.series k).1 ∧
    (z.series k).2.val = (z.val.series k).2 := by
  induction k with
  | zero => simp [series,CBox.series]
  | succ k ih => simp only [series,CBox.series,val_div,val_mul,val_add,ih.1,ih.2,
      Int.natCast_add,Int.natCast_one,and_self]

theorem val_square (z : C) (n : ℕ) : (z.square n).val = z.val.square n := by
  induction n with
  | zero => rfl
  | succ n ih => rw [square,CBox.square,val_mul,ih]

@[simp] theorem val_evalExp (z : C) : z.evalExp.val = z.val.evalExp := by
  simp only [evalExp,CBox.evalExp,val_square,val_grow,(val_series _ _).2,val_div,
    Int.natCast_pow,Int.natCast_one,Nat.cast_ofNat]

end C

section
variable {α β : Type}

def tree (mul : α → α → α) (test : ℕ → α → Bool) (x : α) (K : ℕ) :
    ℕ → ℕ → α → Bool
  | 0,_,_ => true
  | h+1,k,y =>
    if k < K then
      let z := mul y y
      test k y && tree mul test x K h (2*k) z &&
        tree mul test x K h (2*k+1) (mul z x)
    else true

def powers (one : α) (mul : α → α → α) (test : ℕ → α → Bool) (x : α) (K h : ℕ) :=
  test 0 one && tree mul test x K h 1 (mul (mul one one) x)

theorem powers_sound (one : α) (mul : α → α → α) (test : ℕ → α → Bool) (x : α)
    (v : α → β) (p : ℕ → β)
    (hz : v one = p 0)
    (he : ∀ k y, 0 < k → v y = p k → v (mul y y) = p (2*k))
    (ho : ∀ k y, v y = p k → v (mul (mul y y) x) = p (2*k+1))
    {K h : ℕ} (ht : powers one mul test x K h = true)
    (n : ℕ) (hn : n < K) (hn' : n < 2^h) :
    ∃ y : α, v y = p n ∧ test n y = true := by
  obtain ⟨h0,h1⟩ := Bool.and_eq_true_iff.mp ht
  have node (r j : ℕ) (hr : r ≤ h) (hj : 0 < j) (hjK : j < K) (hj' : j < 2^r) :
      ∃ (y : α) (d : ℕ), h < d+r ∧ v y = p j ∧ tree mul test x K d j y = true := by
    induction r generalizing j with
    | zero => rw [pow_zero] at hj'; omega
    | succ r ih =>
      by_cases hj1 : j = 1
      · subst j
        exact ⟨_,h,by omega,ho 0 _ hz,h1⟩
      rw [pow_succ] at hj'
      obtain ⟨y,d,hd,hy,hv⟩ := ih (j/2) (by omega) (by omega) (by omega) (by omega)
      cases d with
      | zero => omega
      | succ d =>
        rw [tree,if_pos (show j/2 < K by omega)] at hv
        obtain ⟨⟨_,hl⟩,hr'⟩ := (and_congr_left' Bool.and_eq_true_iff).mp (Bool.and_eq_true_iff.mp hv)
        rcases Nat.mod_two_eq_zero_or_one j with hj0|hj0
        · have e : 2*(j/2) = j := by omega
          have hq := he (j/2) y (by omega) hy
          rw [e] at hl hq
          exact ⟨_,d,by omega,hq,hl⟩
        · have e : 2*(j/2)+1 = j := by omega
          have hq := ho (j/2) y hy
          rw [e] at hr' hq
          exact ⟨_,d,by omega,hq,hr'⟩
  by_cases hn0 : n = 0
  · subst n
    exact ⟨one,hz,h0⟩
  obtain ⟨y,d,hd,hy,hv⟩ := node h n le_rfl (by omega) hn hn'
  cases d with
  | zero => omega
  | succ d =>
    rw [tree,if_pos hn] at hv
    exact ⟨y,hy,(Bool.and_eq_true_iff.mp (Bool.and_eq_true_iff.mp hv).1).1⟩

end

theorem real_powers (t : ℕ → B → Bool) (x : B)
    {K h : ℕ} (ht : powers B.one B.mul t x K h = true)
    (n : ℕ) (hn : n < K) (hn' : n < 2^h) :
    ∃ y : B, y.val = x.val.pow n ∧ t n y = true := by
  refine powers_sound B.one B.mul t x B.val x.val.pow ?_ ?_ ?_ ht n hn hn'
  · rw [B.val_one,Box.pow.eq_1]; simp
  · intro k y hk hy
    rw [Box.pow.eq_1]
    simp only [show 2*k ≠ 0 by omega,show 2*k/2 = k by omega,
      show 2*k%2 = 0 by omega,↓reduceDIte,↓reduceIte,B.val_mul,hy]
  · intro k y hy
    rw [Box.pow.eq_1]
    simp only [show 2*k+1 ≠ 0 by omega,show (2*k+1)/2 = k by omega,
      show (2*k+1)%2 ≠ 0 by omega,↓reduceDIte,↓reduceIte,B.val_mul,hy]

theorem imag_powers (t : ℕ → C → Bool) (x : C)
    {K h : ℕ} (ht : powers C.one C.mul t x K h = true)
    (n : ℕ) (hn : n < K) (hn' : n < 2^h) :
    ∃ y : C, y.val = x.val.pow n ∧ t n y = true := by
  refine powers_sound C.one C.mul t x C.val x.val.pow ?_ ?_ ?_ ht n hn hn'
  · rw [C.val_one,CBox.pow.eq_1]; simp
  · intro k y hk hy
    rw [CBox.pow.eq_1]
    simp only [show 2*k ≠ 0 by omega,show 2*k/2 = k by omega,
      show 2*k%2 = 0 by omega,↓reduceDIte,↓reduceIte,C.val_mul,hy]
  · intro k y hy
    rw [CBox.pow.eq_1]
    simp only [show 2*k+1 ≠ 0 by omega,show (2*k+1)/2 = k by omega,
      show (2*k+1)%2 ≠ 0 by omega,↓reduceDIte,↓reduceIte,C.val_mul,hy]

end TrackTint
