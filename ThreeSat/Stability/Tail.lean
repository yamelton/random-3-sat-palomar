module
public import ThreeSat.Stability.Averages
import all ThreeSat.Stability.Averages
public import ThreeSat.Stability.Prices
import all ThreeSat.Stability.Prices
public import ThreeSat.MeanSeries
import all ThreeSat.MeanSeries
@[expose] public section


/-!
For the second response operator it suffices to check two endpoints.
At t = 1 use the exact mass of the full series before bounding its tail.
-/

open MeasureTheory Set Finset
noncomputable section

namespace ThreeSat.Stability.Data

variable (P : Data)

theorem bound_I [P.Bounds] (j : ℕ) : β * moment P.ν (j+2) * P.meanB j ≤ q * geo j + (adjust j:ℝ) := by
  rcases lt_or_ge j 50 with hj|hj
  · have hb := (P.caps (j+2) (by omega) (by omega)).2
    have hc : P.meanB j ≤ (priceI j:ℝ) := P.estimate (dualI hj) (P.int_B _)
    refine le_trans ?_ (priceI_bound hj).2
    exact mul_le_mul (mul_le_mul_of_nonneg_left hb β_pos.le) hc (P.meanB_nonneg _)
      (mul_nonneg β_pos.le ((moment_nonneg _ _).trans hb))
  · have hb := (moment_anti P.ν (by omega : 52 ≤ j+2)).trans (P.caps 52 (by decide) (by decide)).2
    rw [show adjust j = 0 by simp [adjust,show j ≠ 0 by omega,show j ≠ 2 by omega,
      show j ≠ 3 by omega],Rat.cast_zero,add_zero]
    refine le_trans ?_ (priceI_tail hj)
    exact mul_le_mul (mul_le_mul_of_nonneg_left hb β_pos.le) (P.meanB_le _) (P.meanB_nonneg _)
      (mul_nonneg β_pos.le ((moment_nonneg _ _).trans hb))

theorem bound_J [P.Bounds] {j : ℕ} (hj : j < 8) : P.meanC j ≤ (priceJ j:ℝ) :=
  P.estimate (dualJ hj) (P.int_C _)

theorem meanC_sum : HasSum P.meanC (avg P.μ/(1-a)) := by
  let f := fun j p => C j (U p) (W p)
  let g := fun p : Pair => (p.2:ℝ)/(1-a)
  have he (p : Pair) : HasSum (fun j => f j p) (g p) := by
    have hc := (legal p).C_full
    rw [show free (U p) (W p) / (1 - W p) = (p.2:ℝ) from by
      rw [show free (U p) (W p) = free (W p) (U p) from by unfold free; ring]
      exact free_ratio p.2.property p.1.property] at hc
    exact hc
  have hm : Mean P.law g (avg P.μ/(1-a)) := (P.mean_field.snd P.μ).div _
  have eq : (fun p => ∑' j, f j p) = g := funext (fun p => (he p).tsum_eq)
  rw [← hm.eq]
  exact hasSum_integral_of_dominated_convergence (F := f) f
    (fun j => (P.int_C j).aestronglyMeasurable)
    (fun j => ae_of_all _ fun p => le_of_eq (Real.norm_of_nonneg ((legal p).C_nonneg j)))
    (ae_of_all _ fun p => (he p).summable) (eq.symm ▸ hm.integrable)
    (ae_of_all _ he)

theorem bound_J_zero [P.Bounds] : β * moment P.ν 1 * P.meanC 0 ≤ q := by
  have hb := (P.caps 1 (by decide) (by decide)).2
  exact le_trans (mul_le_mul (mul_le_mul_of_nonneg_left hb β_pos.le) (P.bound_J (by decide))
    (P.meanC_nonneg _) (mul_nonneg β_pos.le ((moment_nonneg _ _).trans hb))) jzero_real

def correction (j : ℕ) :=
  if j < 8 then ((hi (j+1):ℝ) - (hi 9:ℝ)) * (priceJ j:ℝ) else 0

def upperC (j : ℕ) := ((hi 9:ℝ) * P.meanC j + correction j) * (1-a)

def totalC := (1-a) * (∑ j ∈ range 8, ((hi (j+1):ℝ) - (hi 9:ℝ)) * (priceJ j:ℝ)) +
  (hi 9:ℝ) * avg P.μ

theorem upperC_sum : HasSum P.upperC P.totalC := by
  have hs : HasSum correction
      (∑ j ∈ range 8, ((hi (j+1):ℝ) - (hi 9:ℝ)) * (priceJ j:ℝ)) := by
    have he : HasSum correction (∑ j ∈ range 8, correction j) :=
      hasSum_sum_of_ne_finset_zero fun j hj => by
        rw [correction, if_neg (by simpa using hj)]
    have hh := sum_congr (s₁ := range 8) (s₂ := range 8) rfl
      (fun j hj => show correction j = _ from if_pos (mem_range.mp hj))
    exact hh ▸ he
  have h := ((P.meanC_sum.mul_left (hi 9:ℝ)).add hs).mul_right (1-a)
  convert! h using 1
  unfold totalC
  field_simp [(sub_pos.mpr a_lt_one).ne']
  ring

theorem upperC_bound [P.Bounds] (j : ℕ) :
    (1-a) * (moment P.ν (j+1) * P.meanC j) ≤ P.upperC j := by
  rw [upperC,mul_comm (1-a)]
  apply mul_le_mul_of_nonneg_right _ (sub_nonneg.mpr a_lt_one.le)
  unfold correction
  split
  next hj =>
    have he := mul_le_mul_of_nonneg_right
      (P.caps (j+1) (by omega) (by omega)).2 (P.meanC_nonneg j)
    have hd := mul_le_mul_of_nonneg_left (P.bound_J hj) (sub_nonneg.mpr (priceJ_bound hj).2)
    linarith only [he,hd]
  next hj =>
    rw [add_zero]
    have hb := (moment_anti P.ν (show 9 ≤ j+1 by omega)).trans
      (P.caps 9 (by decide) (by decide)).2
    exact mul_le_mul_of_nonneg_right hb (P.meanC_nonneg j)

theorem totalC_bound [P.Bounds] : β * P.totalC ≤ q := by
  refine le_trans (mul_le_mul_of_nonneg_left (add_le_add le_rfl
    (mul_le_mul_of_nonneg_left P.fields.1.2 ?_)) β_pos.le) jone_real
  exact (moment_nonneg P.ν 9).trans (P.caps 9 (by decide) (by decide)).2

end ThreeSat.Stability.Data
