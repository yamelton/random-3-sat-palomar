module
public import Gap.Base
import all Gap.Base
@[expose] public section


/-! A strict Schur bound at the revealing endpoint. We retain the
first summand of the dissipation functional. -/
open MeasureTheory Set Real Finset Filter ThreeSat.Stability ThreeSat.Info
open scoped ComplexConjugate NNReal Classical Topology
noncomputable section

namespace ThreeSat.Gap

open ThreeSat.Tree ThreeSat.Thin ThreeSat.Extremum ThreeSat.Mellin
open ThreeSat.Link

open ThreeSat.Polarized

variable {E : Experiment}

theorem cost_lower (hp : E.prior = process.data.ν) (h : E.Calibrated) :
    E.hidden ^ 2 ≤ 15 * E.cost := by
  have ha := sum_le_hasSum ({(0,0)} : Finset Info.Index)
    (fun i _ => E.bill_nn i) (Experiment.bill_sum h)
  rw [sum_singleton] at ha
  change Info.weight 0 * price (E.b 1) (E.c 2 0) ≤ E.cost at ha
  rw [Info.weight, price] at ha
  norm_num only [Nat.cast_zero,zero_add,mul_one,one_mul] at ha
  have hl : 2/5 ≤ E.b 1 + 2 * E.c 2 0 :=
    by linarith only [(moments hp).1,(E.c_range 2 0).1]
  rw [Experiment.hidden]
  linarith only [ha,mul_le_mul_of_nonneg_left hl (sq_nonneg (E.b 1 - E.c 2 0))]

theorem rate_slack : 2*(process.rate:ℝ) ≤ (1-1/30000)*β := by
  change 2*(rate:ℝ) ≤ _
  rw [β,rate_eq]
  linarith only [(abs_le.mp sharp).2]

theorem low (hp : E.prior = process.data.ν) (h : E.Calibrated)
    (hle : Coordinate.H E.warning ≤ 5/1000) :
    E.difference process.rate rSP ≤ -(8/10^6)*distance E^2 := by
  have hh : height E.warning ≤ 7/1000 := by
    refine (Coordinate.bound (E:=E.warning) (h.power 1)).trans ?_
    linarith only [hle,Coordinate.pair_mass hp]
  have hd := blend_mean (E:=E.warning) (h.power 1) (Experiment.field_prior hp) spectrum
  have hu := (site_mean spectrum E.warning process.rate).mono
    (hd.scale ((process.rate:ℝ)^2)) (pointwise upper_rate hh)
  have hn := hd.nonneg fun z => by
    rw [Polarized.raw,Polarized.blend,show 2*linear E.warning z*linear E.warning z =
      2*linear E.warning z^2 by ring]
    positivity
  have hx := mul_le_mul_of_nonneg_right rate_slack hn
  rw [mul_assoc (1-1/30000)] at hx
  have hk := hx.trans (mul_le_mul_of_nonneg_left (form_bound h hp schur_check) (by norm_num))
  have hs : distance E ^ 2 ≤ E.hidden ^ 2 :=
    pow_le_pow_left₀ (distance_nonneg h) (min_le_right _ _) _
  have hb : 0 ≤ E.cost := by linarith only [cost_lower hp h, sq_nonneg E.hidden]
  have hl : 63/10 ≤ (process.rate:ℝ) := rate_bounds.1.le
  rw [Experiment.identity h hp rate_eq,Experiment.field]
  linarith only [hu,mul_le_mul_of_nonneg_left hk process.rate.coe_nonneg,
    mul_le_mul_of_nonneg_right hl hb,hb,hs,cost_lower hp h]

end ThreeSat.Gap
