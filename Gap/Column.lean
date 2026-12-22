module
public import Gap.Base
import all Gap.Base
public import ThreeSat.Batch.Endpoint
import all ThreeSat.Batch.Endpoint
@[expose] public section


/-! The first coordinate of the finite inequality controls the
variance explained by the experiment. No further numerical tests
are required for this estimate. -/
open MeasureTheory Set Real Finset Filter ThreeSat.Stability ThreeSat.Info
open scoped ComplexConjugate NNReal Classical Topology
noncomputable section

namespace ThreeSat.Gap

open ThreeSat.Tree ThreeSat.Thin ThreeSat.Extremum ThreeSat.Mellin
open ThreeSat.Link

open ThreeSat.Curvature (design)
open ThreeSat.Blind

variable {E : Experiment}

theorem scale_bounds (m : Info.Index) : design.scale m ∈ Icc (0:ℝ) 9 := by
  by_cases hm : m ∈ design.S
  · have hh : m ∈ Batch.positions :=
      List.mem_toArray.mpr (List.mem_toFinset.mp hm)
    obtain ⟨i,hi,he⟩ := Array.mem_iff_getElem.mp hh
    have hu := (Batch.ready i hi).2
    rw [← Batch.scale_eq (mem_range.mpr hi),Batch.posn,Batch.lookup_eq hi,he] at hu
    refine ⟨?_,(abs_le.mp hu).2⟩
    rw [Split.Design.scale,if_pos hm]
    change 0 ≤ Curvature.up _
    unfold Curvature.up
    exact div_nonneg (Nat.cast_nonneg _) (by norm_num)
  rw [Split.Design.scale,if_neg hm]
  exact ⟨le_rfl,by norm_num⟩

theorem level_large {b c u ρ : ℝ} (hb : 1/4 ≤ b) (hc : b ≤ c) (hu : 0 ≤ u)
    (hr : 6 ≤ ρ) (hd : 2*ρ*3*(c+b)^2 ≤ 4*(282/1000 + (1/2)*u^2)*(b + 2*c)) :
    1 ≤ u := by
  have ha : 1/2 ≤ c+b := by linarith only [hb,hc]
  by_contra! h
  have hl := pow_le_pow_left₀ hu h.le 2
  have he := mul_le_mul_of_nonneg_right hl (show 0 ≤ b+2*c by linarith only [hb,hc])
  have hg := mul_le_mul_of_nonneg_right ha (show 0 ≤ c+b by linarith only [ha])
  linarith only [hd,he,hg,mul_le_mul_of_nonneg_right hr (sq_nonneg (c+b)),hb,hc]

theorem column_scalar {b c u : ℝ} (hb : 1/4 ≤ b) (hc : b ≤ c) (hl : 1 ≤ u)
    (hu : u ≤ 9) :
    (c-b)/40 ≤ (1/2)*u*(c^2-b^2)/(282/1000+(1/2)*u^2) := by
  have hs : 0 ≤ (9-u)*(u-1) := mul_nonneg (sub_nonneg.mpr hu) (sub_nonneg.mpr hl)
  have he : 282/1000+(1/2)*u^2 ≤ 10*u := by linarith only [hs,hl]
  have hx : 1/2 ≤ c+b := by linarith only [hb,hc]
  rw [le_div_iff₀ (by positivity)]
  have hn := sub_nonneg.mpr hc
  linarith only [mul_le_mul_of_nonneg_left he hn, mul_le_mul_of_nonneg_left hx
    (mul_nonneg (show 0 ≤ u by linarith only [hl]) hn)]

def vector (E : Experiment) := design.input (Mellin.step E.warning (diag E).warning)

theorem column (hp : E.prior = process.data.ν) (h : E.Calibrated)
    (hc : design.Covers E (diag E) process.rate) :
    (E.explained/40)^2 ≤ ∑ m ∈ design.S, vector E m ^ 2 := by
  have hb : 1/4 ≤ E.b 2 := by linarith only [(moments hp).2.2]
  have hx : E.b 2 ≤ E.c 2 0 := sub_nonneg.mp (E.explained_nonneg h)
  have he := scale_bounds (0,0)
  have hl : 1 ≤ design.scale (0,0) := by
    have ht := hc (0,0)
    simp only [diag_c, Nat.zero_add,Nat.add_zero,Split.Design.levelD] at ht
    have hr : 63/10 < (process.rate:ℝ) := rate_bounds.1
    exact level_large hb hx he.1 (by linarith only [hr] : 6 ≤ (process.rate:ℝ))
      (by simpa only [show Info.weight 0 = 1/2 by norm_num [Info.weight]] using! ht)
  have hm : (0,0) ∈ design.S := by
    by_contra hn
    rw [Split.Design.scale,if_neg hn] at hl
    norm_num at hl
  have hv : E.explained / 40 ≤ vector E (0,0) := by
    simp only [vector,Split.Design.input,Mellin.step,Experiment.warning_c,diag_c,
      Split.Design.levelD,Nat.zero_add,Nat.add_zero,
      show Info.weight 0 = 1/2 by norm_num [Info.weight]]
    exact column_scalar hb hx hl he.2
  exact (pow_le_pow_left₀ (div_nonneg (E.explained_nonneg h) (by norm_num)) hv 2).trans
    (single_le_sum (f:=fun m => vector E m^2) (fun _ _ => sq_nonneg _) hm)

end ThreeSat.Gap
