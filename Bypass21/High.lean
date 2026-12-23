module
public import Gap.High
import all Gap.High
public import Bypass21.Positions
import all Bypass21.Positions
@[expose] public section


/-! The quantitative high endpoint for the strengthened shortfall threshold.
The only additional matrix assumption is the exact Schur check below. -/
open MeasureTheory Set Real Finset Filter ThreeSat.Stability ThreeSat.Info
open scoped ComplexConjugate NNReal Classical Topology
noncomputable section

namespace Bypass21
open ThreeSat

open ThreeSat.Tree ThreeSat.Thin ThreeSat.Extremum ThreeSat.Mellin
open ThreeSat.Link

open ThreeSat.Spectrum ThreeSat.Blind ThreeSat.Analytic ThreeSat.Discount
open ThreeSat.Gap (moments distance distance_nonneg level_large column_scalar)
open Replay (Safe)
open ThreeSat.Mesh ThreeSat.Enclosure
set_option maxHeartbeats 1500000
set_option maxRecDepth 8192

def Tested := Replay.check positions sizes (Replay.run positions false false)
  (Replay.run positions false true) (Replay.run positions true true) = true

theorem strict_certificate (tested : Tested) {A : Densities} (ha : Canonical A) (hw : Safe)
    (y : Split.Vector) :
    (design.cap+1/100000)*Split.dot design.S (design.amps y) (design.amps y) +
      (1/1000)*(∑ p ∈ design.S, y p^2) ≤ (∑ p ∈ design.S, y p^2) + measured design A y := by
  have h := Replay.strict_result (L:=positions) (a:=sizes) ha hw tested
    (fun i hi => (ready i hi).1) (fun i hi => (ready i hi).2)
    (by rw [positions,List.size_toArray,Table.length_ok]) (input y)
  have he : Linear.len positions.size (input y) = ∑ p ∈ design.S, y p^2 := by
    rw [expand]; rfl
  rw [he,quad_sum,base_matrix] at h
  linarith only [h]

variable {E : Experiment}

theorem scale_bounds (m : Info.Index) : design.scale m ∈ Icc (0:ℝ) 9 := by
  by_cases hm : m ∈ design.S
  · have hh : m ∈ positions :=
      List.mem_toArray.mpr (List.mem_toFinset.mp hm)
    obtain ⟨i,hi,he⟩ := Array.mem_iff_getElem.mp hh
    have hu := (ready i hi).2
    rw [← scale_eq (mem_range.mpr hi),posn,Batch.lookup_eq hi,he] at hu
    refine ⟨?_,(abs_le.mp hu).2⟩
    rw [Split.Design.scale,if_pos hm]
    change 0 ≤ Curvature.up _
    unfold Curvature.up
    exact div_nonneg (Nat.cast_nonneg _) (by norm_num)
  rw [Split.Design.scale,if_neg hm]
  exact ⟨le_rfl,by norm_num⟩

def columnVector (E : Experiment) := design.input (Mellin.step E.warning (diag E).warning)

theorem column (hp : E.prior = process.data.ν) (h : E.Calibrated)
    (hc : design.Covers E (diag E) process.rate) :
    (E.explained/40)^2 ≤ ∑ m ∈ design.S, columnVector E m ^ 2 := by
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
  have hv : E.explained / 40 ≤ columnVector E (0,0) := by
    simp only [columnVector,Split.Design.input,Mellin.step,Experiment.warning_c,diag_c,
      Split.Design.levelD,Nat.zero_add,Nat.add_zero,
      show Info.weight 0 = 1/2 by norm_num [Info.weight]]
    exact column_scalar hb hx hl he.2
  exact (pow_le_pow_left₀ (div_nonneg (E.explained_nonneg h) (by norm_num)) hv 2).trans
    (single_le_sum (f:=fun m => columnVector E m^2) (fun _ _ => sq_nonneg _) hm)

theorem safe (hp : E.prior = process.data.ν) (h : E.Calibrated)
    (hs : Curvature.shortfall E.warning ≤ 98512/10^8) (hr : 2*(process.rate:ℝ) ≤ 13) : Safe := by
  intro i hi j hj
  rw [abs_of_nonneg (Replay.W_nn i j)]
  apply (price_ok h (phase_input hp) hp (prior_enclosure hp) hs hr design rfl hi hj
    (coord_mode _) (coord_mode _)).trans
  unfold Bands.price
  refine (Bands.minor_anti _ (le_refl 0) (Split.weight_mem (h.power 1) ((diag_cal E).power 1)
    _ _).1).trans ?_
  norm_num [Bands.minor,Split.Design.cap,design]

theorem strict (tested : Tested) (hp : E.prior = process.data.ν) (h : E.Calibrated)
    (hs : Curvature.shortfall E.warning ≤ 98512/10^8) :
    design.Strict (frame densities) E.warning (diag E).warning process.rate := by
  have hh : E.warning.prior = (diag E).warning.prior := by
    rw [diag_warning,diag_prior]
  have hw : Match E.warning (diag E).warning process.rate := Match.of_prior (h.power 1) ((diag_cal E).power 1) hh (safe_warning hp upper_rate)
  have he := phase_input hp
  intro y
  have h₁ := strict_certificate tested canonical (safe hp h hs hw.left.rate) y
  have h₂ := measured_le h he hp (prior_enclosure hp) hs hw.left.rate design rfl densities y
  have h₃ := Bands.lower canonical (by norm_num : (0:ℝ) < 20) size.tau hw
    (h.power 1) ((diag_cal E).power 1) y retained retained
  linarith only [h₁,h₂,h₃,Bands.error_bound size y]

theorem high_of (tested : Tested) (hg : Grid.Passed) (hp : E.prior = process.data.ν) (h : E.Calibrated)
    (hs : Curvature.shortfall E.warning ≤ 98512/10^8) :
    E.difference process.rate rSP ≤ -(8/10^6)*distance E^2 := by
  have hc := covers rate_cap h (prior_enclosure hp) hg hs
  have hr : 6 ≤ (process.rate:ℝ) :=
    le_trans (by norm_num : (6:ℝ) ≤ 63/10) rate_bounds.1.le
  rw [blind_tangent (frame densities) h hp rate_eq balanced]
  refine (Split.Design.strict_residual h (diag_cal _) (diag_prior E).symm
    (lt_of_lt_of_le (by norm_num) hr) hc (strict tested hp h hs)).trans ?_
  have h₁ := mul_le_mul (pow_le_pow_left₀ (by norm_num) hr 2)
    (column hp h hc) (sq_nonneg _) (sq_nonneg _)
  have h₂ : distance E ^ 2 ≤ E.explained ^ 2 :=
    pow_le_pow_left₀ (distance_nonneg h) (min_le_left _ _) 2
  unfold columnVector at h₁
  linarith only [h₁,h₂,sq_nonneg E.explained]

end Bypass21
