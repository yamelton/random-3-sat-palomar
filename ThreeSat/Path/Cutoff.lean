module
public import ThreeSat.Path.Atom
import all ThreeSat.Path.Atom
@[expose] public section


open Real MeasureTheory Set Filter Topology ThreeSat.Stability ThreeSat.Tree
noncomputable section

namespace ThreeSat.Path

variable (P : Process)

theorem mass_step (hr : 63/10 ≤ (P.rate:ℝ)) {c : ℝ} (hc : 0 ≤ c) (hu : mass P ≤ 1 - c) :
    mass P ≤ (exp (63/10*c^2))⁻¹ := by
  calc
    _ = exp (-((P.rate:ℝ)*(1-mass P)^2)) := by rw [← neg_mul]; exact mass_eq P
    _ ≤ exp (-(63/10*c^2)) := exp_le_exp.mpr (neg_le_neg (mul_le_mul hr
      (pow_le_pow_left₀ hc (by linarith only [hu]) 2) (sq_nonneg _) P.rate.2))
    _ = _ := exp_neg _

theorem mass_small (hr : 63/10 ≤ (P.rate:ℝ)) : mass P ≤ 7/100 := by
  have ha : mass P ≤ 1-67/100 := by
    refine (mass_step P hr (by norm_num) (mass_upper P)).trans ?_
    have he := Real.sum_le_exp_of_nonneg (by norm_num : (0:ℝ) ≤ 63/10*(428/1000)^2) 5
    rw [inv_le_iff_one_le_mul₀ (exp_pos _)]
    norm_num [Finset.sum_range_succ, Nat.factorial] at he ⊢
    linarith only [he]
  refine (mass_step P hr (by norm_num) ha).trans ?_
  have he := Real.sum_le_exp_of_nonneg (by norm_num : (0:ℝ) ≤ 63/10*(67/100)^2) 6
  rw [inv_le_iff_one_le_mul₀ (exp_pos _)]
  norm_num [Finset.sum_range_succ, Nat.factorial] at he ⊢
  linarith only [he]

theorem small_tendsto :
    Tendsto (fun n : ℕ => ∫ p, small (1/((n:ℝ)+1)) p ∂P.data.law) atTop (𝓝 (mass P)) := by
  rw [← mass_atom P]
  refine tendsto_integral_of_dominated_convergence (fun _ => 1)
    (fun n => (small_meas _).aestronglyMeasurable) (integrable_const _)
    (fun n => ae_of_all _ ?_) (ae_of_all _ ?_)
  · intro p
    rw [Real.norm_eq_abs,abs_of_nonneg (small_range _ p).1]
    exact (small_range _ _).2
  · intro p
    refine tendsto_const_nhds.congr' ?_
    change ∀ᶠ n : ℕ in atTop, (if U p = 0 then (1:ℝ) else 0) = small (1/((n:ℝ)+1)) p
    rcases (legal p).left.eq_or_lt with h|h
    · exact Eventually.of_forall fun n => by
        simp only [small,← h,if_true,if_pos (show (0:ℝ) < 1 / ((n:ℝ)+1) by positivity)]
    · filter_upwards [tendsto_one_div_add_atTop_nhds_zero_nat.eventually (gt_mem_nhds h)]
      with n hn
      simp only [small,if_neg h.ne',if_neg (not_lt.mpr hn.le)]

theorem cutoff (hr : 63/10 ≤ (P.rate:ℝ)) :
    ∃ δ : ℝ, 0 < δ ∧ (∫ p, small δ p ∂P.data.law) ≤ 3/40 := by
  have h : mass P < 3/40 := lt_of_le_of_lt (mass_small P hr) (by norm_num)
  obtain ⟨n,hn⟩ := ((small_tendsto P).eventually (gt_mem_nhds h)).exists
  exact ⟨1/((n:ℝ)+1),by positivity,hn.le⟩

end ThreeSat.Path
