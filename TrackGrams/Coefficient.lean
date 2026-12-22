module
public import TrackGrams.Arithmetic
import all TrackGrams.Arithmetic
@[expose] public section


namespace TrackGrams
open SPA SPA.Global SPA.Global.Reference SPA.ThreeBox
set_option maxHeartbeats 600000
set_option maxRecDepth 8192

def aVal (n j : ℕ) : ℕ → PairI
  | 0 => ⟨one,zero⟩
  | h+1 => nextCoeff (aVal n j h) h n j

theorem aVal_eq (n j H : ℕ) : (coefficientRow n j H).size=H+1 ∧
    ∀ h ≤ H, (coefficientRow n j H)[h]! = aVal n j h := by
  induction H with
  | zero =>
    refine ⟨rfl,?_⟩
    intro h hh
    obtain rfl : h=0 := by omega
    rfl
  | succ H ih =>
    rw [coefficientRow]
    refine ⟨by rw [Array.size_push,ih.1],?_⟩
    intro h hh
    by_cases h' : h ≤ H
    · rw [get_push_lt _ (by rw [ih.1]; omega),ih.2 h h']
    · obtain rfl : h=H+1 := by omega
      rw [← ih.1,get_push_eq,ih.1,ih.2 H le_rfl,aVal]

theorem aVal_ok (n j h : ℕ) : ok (aVal n j h).re=true ∧ ok (aVal n j h).im=true := by
  induction h with
  | zero => exact ⟨within_one.1,within_zero.1⟩
  | succ h ih =>
    have d : 0 < 8*(h+1) := by omega
    let x := aVal n j h
    let b : ℤ := (8*h:ℤ)-4*n
    have r := lower_ok ih.1
    have t := lower_ok ih.2
    exact ⟨I.valid_of_contains (I.contains_overNat (I.contains_add
        (lower_ok (ok_signed ih.1 b)) (I.contains_scale t j)) d),
      I.valid_of_contains (I.contains_overNat (I.contains_sub
        (lower_ok (ok_signed ih.2 b)) (I.contains_scale r j)) d)⟩

def coeffFactor (h : ℕ) : ℕ := max (8*h) (72-8*h) + 64

def coeffCap : ℕ → ℕ
  | 0 => 1
  | h+1 => (coeffCap h * coeffFactor h + (8*(h+1)-1))/(8*(h+1))

theorem coeffCap_succ (h : ℕ) :
    coeffCap h * coeffFactor h ≤ coeffCap (h+1) * (8*(h+1)) := by
  rw [coeffCap]
  let d := 8*(h+1)
  let a := coeffCap h * coeffFactor h
  change a ≤ ((a+(d-1))/d)*d
  rw [Nat.mul_comm]
  have z := Nat.div_add_mod (a+(d-1)) d
  have t := Nat.mod_lt (a+(d-1)) (by omega : 0 < d)
  omega

theorem coeffCap_mono : Monotone coeffCap := by
  apply monotone_nat_of_le_succ
  intro h
  apply Nat.le_of_mul_le_mul_right _ (by omega : 0 < 8*(h+1))
  exact (Nat.mul_le_mul_left _ (by unfold coeffFactor; omega : 8*(h+1) ≤ coeffFactor h)).trans
    (coeffCap_succ h)

theorem coeffCap_bound {h : ℕ} (hm : h ≤ 256) : coeffCap h ≤ 2^47 := by
  apply (coeffCap_mono hm).trans
  decide +kernel

theorem cap_step {n j : ℕ} (hn : n ≤ 18) (hj : j ≤ 64) (h : ℕ) :
    (coeffCap h : ℤ) * unit * |(8*h:ℤ)-4*n| + (coeffCap h : ℤ) * unit * j ≤
      (coeffCap (h+1) : ℤ) * unit * (↑(8*(h+1) : ℕ) : ℤ) := by
  have v : |(8*h:ℤ)-4*n| + j ≤ (coeffFactor h : ℤ) := by
    unfold coeffFactor
    rw [← le_sub_iff_add_le,abs_le]
    omega
  rw [← mul_add]
  have hv := Int.mul_le_mul_of_nonneg_left v (mul_nonneg (by omega : 0 ≤ (coeffCap h : ℤ)) unitP.le)
  refine hv.trans ?_
  rw [mul_right_comm _ unit,mul_right_comm _ unit]
  apply Int.mul_le_mul_of_nonneg_right _ unitP.le
  exact_mod_cast coeffCap_succ h

theorem aVal_cap {n j : ℕ} (hn : n ≤ 18) (hj : j ≤ 64) (h : ℕ) :
    Within (aVal n j h).re ((coeffCap h:ℤ)*unit) ∧
    Within (aVal n j h).im ((coeffCap h:ℤ)*unit) := by
  induction h with
  | zero =>
    rw [aVal,coeffCap]
    simp only [Nat.cast_one,one_mul]
    exact ⟨within_one,within_zero.weaken unitP.le⟩
  | succ h ih =>
    have d : 0 < 8*(h+1) := by omega
    let b : ℤ := (8*h:ℤ)-4*n
    exact ⟨((ih.1.zscale b).plus (ih.2.nscale j)).over d (cap_step hn hj h),
      ((ih.2.zscale b).minus (ih.1.nscale j)).over d (cap_step hn hj h)⟩

def cb : ℤ := 2^47 * unit

theorem aVal_bound {n j h : ℕ} (hn : n ≤ 18) (hj : j ≤ 64) (hm : h ≤ 256) :
    Within (aVal n j h).re cb ∧ Within (aVal n j h).im cb := by
  have H := aVal_cap hn hj h
  have cap : (coeffCap h:ℤ)*unit ≤ cb :=
    Int.mul_le_mul_of_nonneg_right (by exact_mod_cast coeffCap_bound hm) unitP.le
  exact ⟨H.1.weaken cap,H.2.weaken cap⟩

end TrackGrams
