module
public import TrackSharpSum.Spec
import all TrackSharpSum.Spec
public import TrackSharpSum.Cost
import all TrackSharpSum.Cost
public import TrackStairGrid.Rectangle
import all TrackStairGrid.Rectangle
@[expose] public section


/-! Start from the certified widest rectangle. For each of its rows the
omitted columns form one suffix, including a full suffix in a dropped row. -/
open Finset MeasureTheory
open scoped NNReal
noncomputable section

namespace TrackSharpSum
open ThreeSat ThreeSat.Radar ThreeSat.Midpoint ThreeSat.Spectrum ThreeSat.Mesh
open ThreeSat.Info ThreeSat.Mellin ThreeSat.Analytic
set_option Elab.async false
set_option maxHeartbeats 600000
set_option maxRecDepth 8192
set_option exponentiation.threshold 1024

variable {n : ℕ} {m : ℕ → ℕ} {k : ℤ} {F0 F1 R0 R1 : ℕ → ℤ}

private theorem kept {i : ℕ} (h : i<n) : width n m i=m i := by
  rw [width,show Nat.blt i n=true from Nat.ble_eq.mpr h]
  rfl

private theorem dropped {i : ℕ} (h : ¬ i<n) : width n m i=0 := by
  rw [width,show Nat.blt i n=false from
    Bool.eq_false_iff.mpr (fun e => h (Nat.ble_eq.mp e))]
  rfl

private theorem extend (v : ℕ → ℕ → ℝ) (hn : n≤3400) :
    TrackStairGrid.total n m v =
      ∑ i ∈ range 3400, ∑ j ∈ range (width n m i), v i j := by
  unfold TrackStairGrid.total
  calc
    _ = ∑ i ∈ range n, ∑ j ∈ range (width n m i), v i j := by
      exact sum_congr rfl fun i hi => by rw [kept (mem_range.mp hi)]
    _ = _ := sum_subset (range_mono hn) fun i _ hi => by
      rw [dropped (fun h => hi (mem_range.mpr h))]
      simp

private theorem row_omitted (f : ℕ → ℝ) (x y : ℤ) {w : ℕ} (hw : w≤11200)
    (h : ∀ j < 11200, w ≤ j →
      f j ≤ ((x*R0 j+y*R1 j : ℤ):ℝ)/(scale:ℝ)) :
    ∑ j ∈ range 11200, f j ≤
      ∑ j ∈ range w, f j + ((x*suffix R0 w+y*suffix R1 w : ℤ):ℝ)/(scale:ℝ) := by
  rw [← sum_range_add_sum_Ico f hw]
  apply add_le_add_right
  have he (r : ℕ → ℤ) : suffix r w=∑ j ∈ Ico w 11200, r j := by
    rw [suffix,Radar.total_eq,Radar.total_eq,sum_Ico_eq_sub _ hw]
  rw [he R0,he R1,mul_sum,mul_sum,← sum_add_distrib,Int.cast_sum,sum_div]
  exact sum_le_sum fun j hj => h j (mem_Ico.mp hj).2 (mem_Ico.mp hj).1

theorem Budget.omitted (hb : Budget n m k F0 F1 R0 R1) (v : ℕ → ℕ → ℝ)
    (h : ∀ i < 3400, ∀ j < 11200, width n m i ≤ j →
      v i j ≤ ((F0 i*R0 j+F1 i*R1 j : ℤ):ℝ)/(scale:ℝ)) :
    Euclid.total 3400 11200 v ≤ TrackStairGrid.total n m v + ((k:ℝ)-5000)/10^12 := by
  have hscale : 0 < (scale:ℝ) := by unfold scale frontScale rearScale; positivity
  have hl : (loss n m F0 F1 R0 R1 : ℝ)/(scale:ℝ) ≤ ((k:ℝ)-5000)/10^12 := by
    rw [div_le_div_iff₀ hscale (by norm_num : (0:ℝ)<10^12)]
    have he : (loss n m F0 F1 R0 R1 : ℝ) ≤ (allowance k : ℝ) := by exact_mod_cast hb.bound
    apply (mul_le_mul_of_nonneg_right he (by norm_num : (0:ℝ)≤10^12)).trans_eq
    unfold allowance scale frontScale rearScale
    push_cast
    ring
  apply le_trans _ (add_le_add_right hl _)
  rw [Euclid.total,extend v hb.rows,loss,Radar.total_eq,Int.cast_sum,sum_div,← sum_add_distrib]
  refine sum_le_sum fun i hi => row_omitted _ _ _ ?_ (h i (mem_range.mp hi))
  by_cases e : i<n
  · rw [kept e]
    exact (hb.widths i e).1
  · rw [dropped e]
    exact Nat.zero_le _

variable {A B : Chart} {L V : ℕ → ℝ} {E D : Experiment} {r : ℝ≥0} {G : Densities}

private theorem one_factor {x y : ℝ} {p q : ℤ}
    (hx : x ≤ (p:ℝ)/(frontScale:ℝ)) (hy : y ≤ (q:ℝ)/(rearScale:ℝ))
    (hp : 0 ≤ p) (h : 0 ≤ y) :
    x*y ≤ ((p*q:ℤ):ℝ)/(scale:ℝ) := by
  rw [scale,Int.cast_mul,Int.cast_mul,mul_div_mul_comm]
  apply mul_le_mul hx hy h
  exact div_nonneg (by exact_mod_cast hp) (by unfold frontScale; positivity)

theorem compare (hf : FrontTable A L F0 F1) (hr : RearTable B V R0 R1)
    (hv : ∀ j, 0 ≤ V j) (i : ℕ) (hi : i<3400) (j : ℕ) (hj : j<11200) :
    eta (beam A i)^2 * L i *
      (eta (beam B j)^2 * V ((beam B j).key.1 + (if (beam A i).key.1 = 0 then 0 else 1))) ≤
      ((F0 i*R0 j+F1 i*R1 j : ℤ):ℝ)/(scale:ℝ) := by
  have ha := hf.bound i hi
  obtain ⟨hl,hu⟩ := hf.nonneg i hi
  obtain ⟨pl,pu⟩ := hr.nonneg j hj
  have hs : 0 ≤ (scale:ℝ) := by unfold scale frontScale rearScale; positivity
  rw [Int.cast_add,add_div]
  by_cases e : (beam A i).key.1=0
  · rw [if_pos e] at ha
    rw [if_pos e,add_zero]
    apply (one_factor ha (hr.bound0 j hj) hl (mul_nonneg (sq_nonneg _) (hv _))).trans
    exact le_add_of_nonneg_right (div_nonneg (by exact_mod_cast mul_nonneg hu pu) hs)
  · rw [if_neg e] at ha
    rw [if_neg e]
    apply (one_factor ha (hr.bound1 j hj) hu (mul_nonneg (sq_nonneg _) (hv _))).trans
    exact le_add_of_nonneg_left (div_nonneg (by exact_mod_cast mul_nonneg hl pl) hs)

theorem grid (hg : Canonical G) (ha : Sound true A) (hb : Sound false B)
    (hw : Midpoint.covers A B 3400 11200 5000 = true)
    (h : E.Calibrated) (d : D.Calibrated) (hp : E.prior = D.prior)
    (hs : Safe E.warning r) (hf : FrontTable A L F0 F1)
    (hr : RearTable B V R0 R1) (hv : ∀ j, 0 ≤ V j)
    (hc : Budget n m k F0 F1 R0 R1)
    (pointwise : ∀ i < 3400, ∀ j < 11200, sampleGap A B E D r i j ≤
      eta (beam A i)^2 * L i *
      (eta (beam B j)^2 * V ((beam B j).key.1 + (if (beam A i).key.1 = 0 then 0 else 1)))) :
    (∫ z, liftAt E.warning D.warning r z ∂(frame G).law) ≤
      TrackStairGrid.total n m (sampleGap A B E D r) + (k:ℝ)/10^12 := by
  have hfull := TrackStairGrid.constant_grid hg ha hb hw h d hp hs
  have hsum := hc.omitted (sampleGap A B E D r) (fun i hi j hj _ =>
    (pointwise i hi j hj).trans (compare hf hr hv i hi j hj))
  push_cast at hfull
  linarith only [hfull,hsum]

#print axioms grid
end TrackSharpSum


