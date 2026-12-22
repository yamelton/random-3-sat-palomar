module
public import Mathlib.Data.Real.Archimedean
public import Mathlib.Algebra.Order.Floor.Semiring
public import Mathlib.Algebra.Order.Ring.Pow
public import Mathlib.Tactic.FieldSimp
public import Mathlib.Tactic.Linarith
public import Mathlib.Tactic.NormNum
public import Mathlib.Tactic.Positivity
public import Mathlib.Tactic.Ring
@[expose] public section


/-! A rational majorant for the 61st moment residual. The only finite
check compares natural numbers at 120 adjacent pairs of endpoints. -/
namespace Bypass21
open Real
noncomputable section
set_option Elab.async false
set_option maxHeartbeats 180000
set_option maxRecDepth 8192
set_option exponentiation.threshold 4096

def cap (a : ℝ) := min (3/2) (43/20*a)
def bump (d : ℝ) := 1-d+4*d^3/27
def tangent (d : ℝ) := 1/2-2*d/3+4*d^3/27

theorem cap_nonneg {a : ℝ} (ha : 0 ≤ a) : 0 ≤ cap a :=
  le_min (by norm_num) (by positivity)

theorem tangent_bound {a : ℝ} (ha : 0 ≤ a) : |tangent (cap a)| ≤ 1 := by
  have hn := cap_nonneg ha
  have hu : cap a ≤ 3/2 := min_le_left _ _
  rw [abs_le,tangent]
  constructor
  · linarith only [hu,pow_nonneg hn 3]
  linarith only [hn,pow_le_pow_left₀ hn hu 3]

private theorem bump_anti {d e : ℝ} (hd : 0 ≤ d) (he : d ≤ e) (hu : e ≤ 3/2) :
    bump e ≤ bump d := by
  have h₁ := pow_le_pow_left₀ hd (he.trans hu) 2
  have h₂ := pow_le_pow_left₀ (hd.trans he) hu 2
  have h₃ := mul_le_mul (he.trans hu) hu (hd.trans he) (by norm_num)
  have hc : 0 ≤ 1 - 4*(d^2+d*e+e^2)/27 := by linarith only [h₁,h₂,h₃]
  unfold bump
  linarith only [mul_nonneg (sub_nonneg.mpr he) hc]

private theorem bump_line {d : ℝ} (hd : 0 ≤ d) (hu : d ≤ 3/2) :
    bump d ≤ 1-2*d/3 := by
  have hh := mul_le_mul_of_nonneg_right (pow_le_pow_left₀ hd hu 2) hd
  unfold bump
  linarith only [hh]

private def checkAt (j : ℕ) := Nat.ble
  ((24000-86*j)^2*(24000+43*j)*(400^6)^61)
  ((400^6-(j+1)^6)^61*24000^3)

private theorem checked : (List.range 120).all (fun n => checkAt (n+160)) = true := by
  decide +kernel

private theorem grid (j : ℕ) (hl : 160 ≤ j) (hu : j < 280) :
    bump (43/20*((j:ℝ)/400)) ≤ (1-(((j:ℝ)+1)/400)^6)^61 := by
  have h := List.all_eq_true.mp checked (j-160) (List.mem_range.mpr (by omega))
  change checkAt (j-160+160) = true at h
  rw [Nat.sub_add_cancel hl,checkAt,Nat.ble_eq] at h
  have ha : 86*j ≤ 24000 := by omega
  have hb := Nat.pow_le_pow_left (show j+1 ≤ 400 by omega) 6
  have hm := Nat.cast_le (α:=ℝ) |>.mpr h
  simp only [Nat.cast_mul,Nat.cast_pow,Nat.cast_sub ha,Nat.cast_sub hb,Nat.cast_add,
    Nat.cast_ofNat,Nat.cast_one] at hm
  have hx : bump (43/20*((j:ℝ)/400)) =
      (24000-86*(j:ℝ))^2*(24000+43*(j:ℝ))/24000^3 := by unfold bump; ring
  have hy : (1-(((j:ℝ)+1)/400)^6)^61 =
      ((400:ℝ)^6-((j:ℝ)+1)^6)^61 / ((400:ℝ)^6)^61 := by
    rw [←div_pow]
    congr 1
    rw [div_pow]
    field_simp
  rw [hx,hy,div_le_div_iff₀ (by positivity) (by positivity)]
  exact hm

theorem grid_bound {a : ℝ} (ha : 0 ≤ a) (hu : a^6 ≤ 1) :
    bump (cap a) ≤ (1-a^6)^61 := by
  by_cases hm : 3/2 ≤ 43/20*a
  · rw [cap,min_eq_left hm,show bump (3/2) = 0 by norm_num [bump]]
    exact pow_nonneg (sub_nonneg.mpr hu) _
  rw [cap,min_eq_right (not_le.mp hm).le]
  by_cases hl : a ≤ 2/5
  · have hc : 61*a^6 ≤ 2*(43/20*a)/3 := by
      have hh := mul_le_mul_of_nonneg_right (pow_le_pow_left₀ ha hl 5) ha
      rw [pow_succ]
      linarith only [hh,ha]
    have hb := one_add_mul_le_pow (a:=-a^6) (by linarith only [hu]) 61
    rw [←sub_eq_add_neg] at hb
    norm_num at hb
    exact (bump_line (by positivity) (not_le.mp hm).le).trans (by linarith only [hc,hb])
  let j := ⌊400*a⌋₊
  have hj : (j:ℝ) ≤ 400*a := Nat.floor_le (by positivity)
  have hk : 400*a < (j:ℝ)+1 := Nat.lt_floor_add_one _
  have hj₀ : 160 ≤ j := by
    apply Nat.le_floor
    norm_num
    linarith only [hl]
  have hj₁ : j < 280 := by exact_mod_cast (show (j:ℝ) < 280 by linarith only [hj,hm])
  have he : 43/20*((j:ℝ)/400) ≤ 43/20*a := by linarith only [hj]
  refine (bump_anti (by positivity) he (not_le.mp hm).le).trans ((grid j hj₀ hj₁).trans ?_)
  have hh : ((j:ℝ)+1)/400 ≤ 1 := by linarith only [hj,hm]
  exact pow_le_pow_left₀ (sub_nonneg.mpr (pow_le_one₀ (by positivity) hh))
    (sub_le_sub_left (pow_le_pow_left₀ ha (by linarith only [hk]) 6) _) _

#print axioms grid_bound
end
end Bypass21
