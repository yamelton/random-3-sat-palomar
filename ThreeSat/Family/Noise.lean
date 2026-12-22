module
public import ThreeSat.Family.Small
import all ThreeSat.Family.Small
@[expose] public section


/-! Summing the exterior charges. Each fixed distance has a vanishing
cost. All distances together have a uniform geometric bound. -/
open Filter Finset ThreeSat.Discrete Real ThreeSat.Network
open scoped Classical Topology
noncomputable section

namespace ThreeSat.Survey

open ThreeSat.Path

def portion (S : ℕ → Scheme) (n d : ℕ) :=
  if d < n then ((S n).build n).both ((S n).H n) d else 0

namespace Family
variable {r B τ : ℝ} {S : ℕ → Scheme} (h : Family S r B τ)
include h

theorem majorant : ∃ K : ℝ, 0 < K ∧ ∀ n d, ‖portion S n d‖ ≤ K * τ^d := by
  obtain ⟨C,hc,hw⟩ := h.waves
  have hb := h.pos
  have hr := h.rate.1
  refine ⟨2*(128+48*C),by positivity,fun n d => ?_⟩
  rw [portion]
  split
  · rename_i hd
    let t := ((B+1)/τ)^d
    have ht : 0 < t := by unfold t; positivity
    have he (b) : t*(S n).editCost b ≤ τ^d := by
      refine (mul_le_mul_of_nonneg_left ((h.edit n b).trans
        (pow_le_pow_of_le_one h.shrinking_rate.1.le h.shrinking_rate.2.le hd.le)) ht.le).trans_eq ?_
      unfold t shrinking
      rw [← mul_pow]
      congr 1
      field_simp
    have hu : B^d/t ≤ τ^d := by
      unfold t
      rw [← div_pow]
      refine pow_le_pow_left₀ (by positivity) ?_ _
      rw [div_le_iff₀ (by positivity),mul_div_cancel₀ _ hr.ne']
      linarith
    have hh (b) : ((S n).build n).term ((S n).H n) b d ≤ (128+48*C)*τ^d := by
      refine ((S n).far (h.bounded n).children b hd.le ((S n).H n) ht).trans ?_
      linarith only [he b,hu,(hw n (!b)).2 d hd.le]
    rw [Plant.both,Real.norm_eq_abs,abs_of_nonneg (add_nonneg
      (Plant.term_nn _ _ _ _) (Plant.term_nn _ _ _ _))]
    linarith only [hh true,hh false]
  · rw [norm_zero]; positivity

theorem portion_limit (d : ℕ) : Vanishes (fun n => portion S n d) := by
  refine ((h.fixed_depth true d).plus (h.fixed_depth false d)).congr' ?_
  filter_upwards [eventually_gt_atTop d] with n hn
  rw [portion,if_pos hn]; rfl

theorem noise : Vanishes (fun n => ((S n).build n).noise ((S n).H n)) := by
  obtain ⟨K,_,hk⟩ := h.majorant
  have hh := tendsto_tsum_of_dominated_convergence (f := portion S) (g := fun _ => 0)
    ((summable_geometric_of_lt_one h.rate.1.le h.rate.2).mul_left K)
    h.portion_limit (Eventually.of_forall hk)
  rw [tsum_zero] at hh
  exact hh.congr' (Eventually.of_forall fun n =>
    (tsum_eq_sum (s := range n) (fun d hd => if_neg (mt mem_range.mpr hd))).trans
      (sum_congr rfl fun d hd => if_pos (mem_range.mp hd)))

theorem accurate {η : ℝ} (he : 0 < η) :
    ∀ᶠ n in atTop, Accurate ((S n).build n) ((S n).H n) (common B) η := by
  filter_upwards [h.noise.eventually_le_const he,(h.inside true).eventually_le_const he,
    (h.inside false).eventually_le_const he] with n hn ht hf
  have hb := h.bounded n
  exact ⟨he,⟨h.pos.le.trans hb.common_le,fun b => (hb.children.2 b).trans hb.common_le⟩,
    hb.beta.trans hb.common_le,hb.complexity n,hn,fun b => by cases b; exact hf; exact ht⟩

end Family
open Plant
def peels (S : ℕ → Scheme) := ∀ a : ℝ, 0 < a → ∃ k : ℕ,
  ∀ᶠ n in atTop, ((S n).build n).avg true (demand ((S n).H n) act k) ≤ a

def controls (S : ℕ → Scheme) := ∀ a : ℝ, 0 < a →
  ∀ᶠ n in atTop, BinaryBound ((S n).build n) ((S n).H n) a

theorem Family.criterion {r B τ : ℝ} {S : ℕ → Scheme} (h : Family S r B τ)
    (hp : peels S) (hc : controls S) : LocalCriterion r := by
  refine ⟨common B,h.pos.trans_le (h.bounded 0).common_le,fun a ha => ?_⟩
  obtain ⟨k,hk⟩ := hp a ha
  refine ⟨k,fun η he => ?_⟩
  have hd : Vanishes (fun n => |(S n).ratio-r|) := by
    simpa [Real.dist_eq] using tendsto_iff_dist_tendsto_zero.mp h.density
  obtain ⟨n,hg,hm,hu,hl,hr⟩ :=
    ((h.accurate he).and (hk.and ((hc a ha).and ((h.cheap.eventually_le_const ha).and
      (hd.eventually_le_const ha))))).exists
  exact ⟨_,act,_,h.canon n,(S n).responsible n,ignore_history,(S n).twins_H n,hg,hr,hl,hm,hu⟩

end ThreeSat.Survey

