module
public import ThreeSat.FixedLog.Series
import all ThreeSat.FixedLog.Series
@[expose] public section


/-! Range reduction and the total absolute error in the negative log. -/
open Set Filter Finset Real
open scoped Classical Topology

namespace ThreeSat.FixedLog

open ThreeSat.Quadrature


variable {x d : ℤ}

theorem log_ratio (hd : 0 < d) (hx : x ≤ d) (hu : d ≤ x*2) :
    |(prec:ℝ)*(-log ((x:ℝ)/d)) - halfLog x d| ≤ 1000 := by
  let t := ((d-x:ℤ):ℝ)/(d+x:ℤ)
  have he : t = ((d:ℝ)-x)/(d+x) := by unfold t; push_cast; rfl
  have ha : (x:ℝ) ≤ d := by exact_mod_cast hx
  have hb : (0:ℝ) < d := by exact_mod_cast hd
  have hc : (d:ℝ) ≤ x*2 := by exact_mod_cast hu
  have hp : (0:ℝ) < x := by linarith
  have ht : t ∈ Icc (0:ℝ) (1/3) := by
    rw [he]
    exact ⟨div_nonneg (sub_nonneg.mpr ha) (by positivity),
      (div_le_iff₀ (by positivity)).mpr (by linarith)⟩
  have hh : log (1+t)-log (1-t) = -log ((x:ℝ)/d) := by
    rw [← log_div (by linarith [ht.1] : 1+t ≠ 0) (by linarith [ht.2] : 1-t ≠ 0),
      ← log_inv,show (1+t)/(1-t) = ((x:ℝ)/d)⁻¹ by
        rw [inv_div,div_eq_div_iff (by linarith [ht.2]) hp.ne',he]; field_simp; ring]
  have h := mul_le_mul_of_nonneg_left (tail ht 34) prec_real.le
  rw [← abs_of_nonneg prec_real.le,← abs_mul,mul_sub,hh] at h
  have h' := series_error (show 0 < d+x by omega) (show t = _ from rfl) ht 34
  refine (abs_sub_le _ ((prec:ℝ)*(∑ i ∈ range 34,term t i)) _).trans ((add_le_add h h').trans ?_)
  norm_num [prec]

theorem ln2_error : |(prec:ℝ)*log 2 - ln2| ≤ 1000 := by
  have h := log_ratio (d:=2) (x:=1) (by decide) (by decide) (by decide)
  rw [Int.cast_one,Int.cast_ofNat,one_div,log_inv,neg_neg] at h
  exact h

theorem shift_range {e : ℕ} (hx : 0 < x) (hu : x ≤ 2^e) :
    x*2^(shift e x) ≤ 2^e ∧ (2:ℤ)^e ≤ x*2^(shift e x)*2 := by
  have hx' : x.natAbs ≠ 0 := by omega
  have hb : x.natAbs ≤ 2^e := by exact_mod_cast (show (x.natAbs:ℤ) ≤ 2^e by
    rw [Int.natAbs_of_nonneg hx.le]; exact hu)
  have hr : x.natAbs.log2 ≤ e := by
    apply Nat.le_of_lt_succ
    apply (Nat.log2_lt (k:=e+1) hx').mpr
    rw [pow_succ]; omega
  have h₁ := Nat.log2_self_le hx'
  have h₂ := Nat.lt_log2_self (n:=x.natAbs)
  have ha : x.natAbs*2^(shift e x) ≤ 2^e ∧ 2^e ≤ x.natAbs*2^(shift e x)*2 := by
    by_cases h : x.natAbs.log2 = e
    · simp [shift,h]
      rw [h] at h₁
      omega
    have hh : e = x.natAbs.log2+1+shift e x := by unfold shift; omega
    constructor
    · refine (Nat.mul_le_mul_right _ h₂.le).trans (le_of_eq ?_)
      rw [← pow_add,← hh]
    · refine le_trans ?_ (Nat.mul_le_mul_right 2 (Nat.mul_le_mul_right _ h₁))
      rw [mul_right_comm,← pow_succ,← pow_add,← hh]
  have hb' : (x.natAbs:ℤ)*2^(shift e x) ≤ 2^e ∧
    (2:ℤ)^e ≤ (x.natAbs:ℤ)*2^(shift e x)*2 := by exact_mod_cast ha
  rwa [Int.natAbs_of_nonneg hx.le] at hb'

theorem error {e : ℕ} (he : e ≤ 310) (hx : 0 < x) (hu : x ≤ 2^e) :
    |(prec:ℝ)*(-log ((x:ℝ)/2^e)) - fixed e x| ≤ 400000 := by
  let k := shift e x
  have hk : (k:ℝ) ≤ 310 := by exact_mod_cast (show k ≤ 310 from (Nat.sub_le _ _).trans he)
  obtain ⟨a,b⟩ := shift_range hx hu
  have h := log_ratio (show (0:ℤ)<2^e by positivity) a b
  push_cast at h
  have hh := mul_le_mul_of_nonneg_left ln2_error (Nat.cast_nonneg (α:=ℝ) k)
  rw [← abs_of_nonneg (Nat.cast_nonneg (α:=ℝ) k),← abs_mul,mul_sub,abs_of_nonneg (Nat.cast_nonneg (α:=ℝ) k)] at hh
  have h0 : (0:ℝ) < x := by exact_mod_cast hx
  have hi : (prec:ℝ)*(-log ((x:ℝ)/2^e)) = k*(prec*log 2) +
      prec*(-log ((x:ℝ)*2^k/2^e)) := by
    rw [log_div h0.ne' (by positivity),log_div (by positivity) (by positivity),
      log_mul h0.ne' (by positivity),log_pow,log_pow]
    ring
  rw [hi,fixed,Int.cast_add,Int.cast_mul,Int.cast_natCast,add_sub_add_comm]
  exact (abs_add_le _ _).trans ((add_le_add hh h).trans (by linarith only [hk]))

end ThreeSat.FixedLog
