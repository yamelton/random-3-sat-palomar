module
public import TrackTint.Product
import all TrackTint.Product
@[expose] public section


/-!
This enclosure is for the output integers of the rounded operations.
The extra three units after division cover movement of both rounded
centres and the rounding of the error component.
-/
namespace TrackTint
open ThreeSat.Enclosure TrackPower TrackStability
set_option maxHeartbeats 1500000
set_option maxRecDepth 8192

structure Encl (x : Box) (y : B) : Prop where
  nonneg : 0 ≤ x.err
  delta : |x.mid-y.val.mid|+x.err ≤ y.val.err

namespace Encl
variable {x z : Box} {y w : B}

theorem exactVal (y : B) : Encl y.val y := by
  refine ⟨Int.natCast_nonneg _,?_⟩
  simp only [sub_self,abs_zero,zero_add,le_refl]

theorem ends (h : Encl x y) : y.val.lo ≤ x.hi ∧ x.hi ≤ y.val.hi := by
  have hd := abs_le.mp (le_sub_iff_add_le.mpr h.delta)
  have he := h.nonneg
  unfold Box.lo Box.hi
  omega

theorem grow (h : Encl x y) (k : ℕ) : Encl (x.grow k) (y.grow k) := by
  refine ⟨add_nonneg h.nonneg (Int.natCast_nonneg _),?_⟩
  rw [B.val_grow]
  simp only [Box.grow,← add_assoc]
  exact add_le_add h.delta (le_refl _)

theorem add (h : Encl x y) (g : Encl z w) : Encl (x+z) (y.add w) := by
  refine ⟨add_nonneg h.nonneg g.nonneg,?_⟩
  rw [B.val_add]
  change |x.mid+z.mid-(y.val.mid+w.val.mid)|+(x.err+z.err) ≤ y.val.err+w.val.err
  rw [add_sub_add_comm]
  exact (add_le_add (abs_add_le ..) (le_refl _)).trans
    ((add_add_add_comm ..).trans_le (add_le_add h.delta g.delta))

private theorem rounded {a b c e d : ℤ} (hd : 0 < d) (h : |a-c| + b ≤ e) :
    |a/d-c/d| + (b/d+2) ≤ e/d + 2 + 3 := by
  have h₁ := Int.ediv_mul_le c hd.ne'
  have h₂ := Int.lt_ediv_add_one_mul_self c hd
  have h₃ := Int.lt_ediv_add_one_mul_self e hd
  rw [add_mul,one_mul] at h₂ h₃
  have hc : |c-c/d*d| ≤ d := by rw [abs_le]; omega
  have hm : |a-c/d*d| + b ≤ (e/d+2)*d := by
    have ht := abs_add_le (a-c) (c-c/d*d)
    rw [sub_add_sub_cancel] at ht
    rw [add_mul,two_mul]
    omega
  have hr := round_div (m:=1) (a:=a) (b:=b) (c:=c/d) (t:=e/d+2) (by decide) hd
    (by simpa only [one_mul] using hm)
  simpa only [one_mul,mul_one] using hr

def divB (v : B) (k : ℕ) := (v.div k).grow 3

theorem div (h : Encl x y) {k : ℕ} (hk : 0 < k) : Encl (x.div k) (divB y k) := by
  have hd : (0:ℤ) < k := by exact_mod_cast hk
  refine ⟨add_nonneg (Int.ediv_nonneg h.nonneg hd.le) (by decide),?_⟩
  rw [divB,B.val_grow,B.val_div]
  exact rounded hd h.delta

private theorem norm (h : Encl x y) : |x.mid| + x.err ≤ |y.val.mid| + y.val.err := by
  have ht := abs_add_le (x.mid-y.val.mid) y.val.mid
  rw [sub_add_cancel] at ht
  have := h.delta
  omega

private theorem raw (h : Encl x y) (g : Encl z w) :
    |x.mid*z.mid-y.val.mid*w.val.mid| + (mag x.mid*z.err+x.err*z.size) ≤
      mag y.val.mid*w.val.err + y.val.err*w.val.size := by
  have ht : |x.mid*z.mid-y.val.mid*w.val.mid| ≤
      |x.mid-y.val.mid| * |z.mid| + |y.val.mid| * |z.mid-w.val.mid| := by
    rw [show x.mid*z.mid-y.val.mid*w.val.mid =
      (x.mid-y.val.mid)*z.mid + y.val.mid*(z.mid-w.val.mid) by ring]
    exact (abs_add_le ..).trans_eq (by rw [abs_mul,abs_mul])
  have hx : |x.mid| ≤ |x.mid-y.val.mid|+|y.val.mid| := by
    simpa only [sub_add_cancel] using abs_add_le (x.mid-y.val.mid) y.val.mid
  simp only [Box.size,mag_abs]
  calc
    _ ≤ |y.val.mid| * (|z.mid-w.val.mid|+z.err) +
        (|x.mid-y.val.mid|+x.err) * (|z.mid|+z.err) := by
      refine (add_le_add ht (add_le_add (mul_le_mul_of_nonneg_right hx g.nonneg)
        (le_refl _))).trans_eq ?_
      ring
    _ ≤ _ := add_le_add (mul_le_mul_of_nonneg_left g.delta (abs_nonneg _))
              (mul_le_mul h.delta g.norm (add_nonneg (abs_nonneg _) g.nonneg)
                (Int.natCast_nonneg _))

def mulB (v u : B) := (v.mul u).grow 3

theorem mul (h : Encl x y) (g : Encl z w) : Encl (x*z) (mulB y w) := by
  have hd : 0 < D := by decide +kernel
  have hn : 0 ≤ mag x.mid*z.err+x.err*z.size := by
    rw [Box.size,mag_abs,mag_abs]
    exact add_nonneg (mul_nonneg (abs_nonneg _) g.nonneg)
      (mul_nonneg h.nonneg (add_nonneg (abs_nonneg _) g.nonneg))
  refine ⟨add_nonneg (Int.ediv_nonneg hn hd.le) (by decide),?_⟩
  rw [mulB,B.val_grow,B.val_mul]
  exact rounded hd (h.raw g)

def seriesB (v : B) : ℕ → B × B
  | 0 => (B.one,B.zero)
  | n+1 =>
    let a := seriesB v n
    (divB (mulB a.1 v) (n+1), a.2.add a.1)

theorem series (h : Encl x y) (n : ℕ) :
    Encl (x.series n).1 (seriesB y n).1 ∧ Encl (x.series n).2 (seriesB y n).2 := by
  induction n with
  | zero =>
    simpa only [Box.series,seriesB,B.val_one,B.val_zero] using
      And.intro (exactVal B.one) (exactVal B.zero)
  | succ n ih =>
    simp only [Box.series,seriesB,← Int.natCast_one,← Int.natCast_add]
    exact ⟨(ih.1.mul h).div (Nat.succ_pos n),ih.2.add ih.1⟩

def squareB (v : B) : ℕ → B
  | 0 => v
  | n+1 =>
    let a := squareB v n
    mulB a a

theorem square (h : Encl x y) (n : ℕ) : Encl (x.square n) (squareB y n) := by
  induction n with
  | zero => exact h
  | succ n ih => exact ih.mul ih

def expB (v : B) :=
  let t := divB v (2^26)
  squareB ((seriesB t 20).2.grow 1) 26

theorem exp (h : Encl x y) : Encl x.evalExp (expB y) := by
  have e := ((((h.div (k:=2^26) (by decide)).series 20).2.grow 1).square 26)
  simpa only [Box.evalExp,expB,Int.natCast_pow,Nat.cast_ofNat,Int.natCast_one] using e

end Encl
end TrackTint
