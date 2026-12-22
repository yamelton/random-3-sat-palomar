module
public import ThreeSat.Thin.Cost
import all ThreeSat.Thin.Cost
public import ThreeSat.Thin.Hidden
import all ThreeSat.Thin.Hidden
@[expose] public section


/-! The information inequality close to complete revelation.
All numerical bounds here are inequalities over rationals. -/
open MeasureTheory Set Real Finset ThreeSat.Stability ThreeSat.Info
open scoped NNReal Classical Topology
noncomputable section

namespace ThreeSat.Thin


open ThreeSat.Tree
variable {E : Experiment} {P : Process} {r : ℝ}

theorem scalar {s v w c d R : ℝ} (hs : 0 ≤ s) (hv : 0 ≤ v) (hc : 0 ≤ c)
    (hr : 0 ≤ R) (hr' : 2*R ≤ β) (hw : β*w^2 ≤ q*(4*c)) (hp : v^2 ≤ 4*c)
    (hd : d ≤ 1/1000) (he : s^2 ≤ R*s*(w+v*d)) :
    s^2 ≤ 998/1000 * (2*R) * c := by
  let z := √(4*c)
  have hz : z ^ 2 = 4*c := Real.sq_sqrt (by positivity)
  have hn : 0 ≤ z := Real.sqrt_nonneg _
  have hx : v ≤ z := Real.le_sqrt_of_sq_le hp
  have ha : w ≤ (2782/10000)*z := by
    unfold β q at hw
    apply le_of_sq_le_sq _ (by positivity)
    rw [mul_pow,hz]
    linarith only [hw,hc]
  have hb : w + v*d ≤ (2792/10000)*z := by
    linarith only [ha,hx,mul_le_mul_of_nonneg_left hd hv]
  have hu : s ≤ R * ((2792/10000)*z) := by
    rcases hs.eq_or_lt with h|h
    · rw [← h]; positivity
    apply le_of_mul_le_mul_left _ h
    linarith only [he,mul_le_mul_of_nonneg_left hb (mul_nonneg hr hs)]
  refine (pow_le_pow_left₀ hs hu 2).trans ?_
  rw [mul_pow,mul_pow,hz]
  unfold β at hr'
  linarith only [mul_le_mul_of_nonneg_right hr' (mul_nonneg hr hc),mul_nonneg hr hc]

theorem cut_bound [P.data.Bounds] (h : E.Calibrated) (hp : E.prior = P.data.ν)
    (hr : 2*(P.rate:ℝ) ≤ β) (hb : E.hidden ≤ 1/10^8) (N L : ℕ) :
    size L (side N (E.field P.rate).deficit) ^ 2 ≤
      998/1000 * (2*(P.rate:ℝ)) * E.cost := by
  let u := (E.field P.rate).deficit
  obtain ⟨t,ht,he⟩ := projected (h.power 1) P.rate N L u
  change Mean _ _ (projection N L u u) at he
  rw [projection_self] at he
  have hn := along_prior hp ht
  have hh := along_hidden h hp ht
  unfold Experiment.warning at hh
  have hm := inverse_le hn
  have hi := integrate_bound ((path_cal (h.power 1) ht).sign P.rate) hn
    (by norm_num : (0:ℝ) < 7000) N L u E.warning.deficit he
  exact scalar (size_nn _ _) (size_nn _ _) (cost_nn E) P.rate.2 hr
    (action_sq h hp N L) (demand_sq h N L)
    (by linarith only [hh,hm,hb]) hi

theorem square_bound [P.data.Bounds] (h : E.Calibrated) (hp : E.prior = P.data.ν)
    (hr : 2*(P.rate:ℝ) ≤ β) (hb : E.hidden ≤ 1/10^8) :
    (E.field P.rate).square ≤ 998/1000 * (2*(P.rate:ℝ)) * E.cost := by
  apply (E.field P.rate).square_sum.summable.tsum_le_of_sum_le
  intro s
  obtain ⟨N,hn⟩ := exists_nat_subset_range (s.image Prod.fst)
  obtain ⟨L,hl⟩ := exists_nat_subset_range (s.image Prod.snd)
  have he : s ⊆ range N ×ˢ range L := fun i hi => mem_product.mpr
    ⟨hn (mem_image_of_mem _ hi),hl (mem_image_of_mem _ hi)⟩
  refine (sum_le_sum_of_subset_of_nonneg he (fun i _ _ =>
    mul_nonneg (weight_pos _).le (sq_nonneg _))).trans ?_
  rw [sum_product,sum_comm]
  simpa only [size_sq,side_sq] using cut_bound h hp hr hb N L

theorem polar [P.data.Bounds] (h : E.Calibrated) (hp : E.prior = P.data.ν)
    (hr : 2*(P.rate:ℝ) ≤ β) (he : (P.rate:ℝ) = 3*r/2) (hb : E.hidden ≤ 1/10^8) :
    E.difference P.rate r ≤ - (P.rate:ℝ) * E.cost / 250 := by
  rw [Experiment.identity h hp he]
  linarith only [square_bound h hp hr hb]

end ThreeSat.Thin
