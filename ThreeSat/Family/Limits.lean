module
public import ThreeSat.Family.Uniform
import all ThreeSat.Family.Uniform
@[expose] public section


/-! The depth and truncation can be taken along a single sequence. -/
open Filter Finset ThreeSat.Discrete Real ThreeSat.Network
open scoped Classical Topology
noncomputable section

namespace ThreeSat.Survey

open ThreeSat.Path

abbrev Vanishes (f : ℕ → ℝ) := Tendsto f atTop (𝓝 0)
namespace Vanishes
variable {f g : ℕ → ℝ}

theorem plus (h : Vanishes f) (hg : Vanishes g) : Vanishes (fun n => f n + g n) := by
  simpa only [zero_add] using h.add hg
theorem scale (h : Vanishes f) (a : ℝ) : Vanishes (fun n => a*f n) := by
  simpa only [mul_zero] using h.const_mul a
theorem times (h : Vanishes f) (a : ℝ) : Vanishes (fun n => f n*a) := by
  simpa only [zero_mul] using h.mul_const a

theorem le (h : Vanishes f) (hn : ∀ n, 0 ≤ g n) (hu : ∀ n, g n ≤ f n) :
    Vanishes g := squeeze_zero hn hu h

theorem sublinear (B : ℝ) (hf : Vanishes f) (hn : ∀ n, 0 ≤ g n)
    (hu : ∀ t : ℝ, 0 < t → ∀ᶠ n in atTop, g n ≤ t*f n+B/t) : Vanishes g := by
  apply tendsto_order.mpr
  refine ⟨fun a ha => Eventually.of_forall fun n => ha.trans_le (hn n),fun a ha => ?_⟩
  let t := (|B|+1)/a
  have ht : 0 < t := by unfold t; positivity
  have he : B/t < a := (div_lt_iff₀ ht).mpr (by
    unfold t; rw [mul_div_cancel₀ _ ha.ne']; linarith only [le_abs_self B])
  have hh : Tendsto (fun n => t*f n+B/t) atTop (𝓝 (B/t)) := by
    simpa only [zero_add] using (hf.scale t).add_const (B/t)
  exact ((hu t ht).and (hh.eventually_lt_const he)).mono fun _ e => e.1.trans_lt e.2

theorem sublinear_add {r : ℕ → ℝ} (B : ℝ) (hf : Vanishes f) (hr : Vanishes r)
    (hn : ∀ n, 0 ≤ g n) (hu : ∀ t : ℝ, 0 < t → ∀ᶠ n in atTop, g n ≤ t*f n+B/t+r n) :
    Vanishes g := by
  have hz : Vanishes (fun n => max 0 (g n-r n)) := by
    apply tendsto_order.mpr
    refine ⟨fun a ha => Eventually.of_forall fun _ => ha.trans_le (le_max_left _ _),
      fun a ha => ?_⟩
    let t := (|B|+1)/a
    have ht : 0 < t := by unfold t; positivity
    have he : B/t < a := (div_lt_iff₀ ht).mpr (by
      unfold t; rw [mul_div_cancel₀ _ ha.ne']; linarith only [le_abs_self B])
    have hh : Tendsto (fun n => t*f n+B/t) atTop (𝓝 (B/t)) := by
      simpa only [zero_add] using (hf.scale t).add_const (B/t)
    filter_upwards [hu t ht,hh.eventually_lt_const he] with n ht' ha'
    exact max_lt ha (by linarith only [ht',ha'])
  exact (hz.plus hr).le hn fun n => sub_le_iff_le_add.mp (le_max_right _ _)

end Vanishes

def shrinking (τ B : ℝ) := τ^2/(B+1)

structure Family (S : ℕ → Scheme) (r B τ : ℝ) : Prop where
  rate : τ ∈ Set.Ioo (0:ℝ) 1
  bounded : ∀ n, Bounded (S n) B
  canon : ∀ n, Canonical (S n).toFrame
  density : Tendsto (fun n => (S n).ratio) atTop (𝓝 r)
  cheap : Vanishes (fun n => (S n).penalty)
  tiny : ∀ b, Vanishes (fun n => (S n).drift b)
  edit : ∀ n b, (S n).editCost b ≤ shrinking τ B ^ n
  waves : ∃ C : ℝ, 0 < C ∧ ∀ n b, (S n).wave 1 b n diff ≤ C*τ^n ∧
    ∀ d ≤ n, (S n).wave 0 b d clip ≤ C*τ^d

namespace Family
variable {r B τ : ℝ} {S : ℕ → Scheme} (h : Family S r B τ)
include h

theorem pos : 0 < B := (h.bounded 0).pos

theorem shrinking_rate : shrinking τ B ∈ Set.Ioo (0:ℝ) 1 := by
  have hb := h.pos
  have hr := h.rate.1
  refine ⟨div_pos (pow_pos hr _) (by positivity), (div_lt_one (by positivity)).mpr ?_⟩
  nlinarith only [h.rate.2,hr,hb]

theorem edits (b : Bool) : Vanishes (fun n => (S n).editCost b) :=
  squeeze_zero (fun _ => Law.E_nonneg _ fun _ => Law.E_nonneg _ fun _ => (Law.tv_range _ _).1)
    (fun n => h.edit n b) (tendsto_pow_atTop_nhds_zero_of_lt_one
      h.shrinking_rate.1.le h.shrinking_rate.2)

theorem bills (b : Bool) : Vanishes (fun n => (S n).totalBill b) := by
  refine ((h.tiny b).times 5).le (fun _ => Law.E_nonneg _ fun _ =>
    Law.E_nonneg _ fun _ => (Law.tv_range _ _).1) ?_
  exact fun n => ((S n).totalBill_le b).trans (mul_le_mul_of_nonneg_left
    ((h.bounded n).cap _) ((S n).drift_nn b))

theorem deviations (b : Bool) : Vanishes (fun n => (S n).deviation b n) := by
  obtain ⟨C,_,hc⟩ := h.waves
  have hv : Vanishes (fun n => τ^n) :=
    tendsto_pow_atTop_nhds_zero_of_lt_one h.rate.1.le h.rate.2
  have hs : Vanishes (fun n => (S n).deviation b n ^ 2) :=
    (hv.scale C).le (fun _ => sq_nonneg _) fun n => ((S n).deviation_wave b n).trans (hc n b).1
  simpa only [sqrt_zero,Real.sqrt_sq ((S _).dev_nn _ _)] using hs.sqrt

theorem spread (b : Bool) : Vanishes (fun n => (S n).spread b n) := by
  refine Vanishes.sublinear_add B (((h.deviations (!b)).scale B).scale 3)
    ((h.tiny b).plus (h.deviations b)) (fun _ => Law.E_nonneg _ fun _ =>
      Law.E_nonneg _ fun _ => abs_nonneg _) (fun t ht => Eventually.of_forall fun n => ?_)
  refine ((S n).spread_bound b n ht).trans (add_le_add (add_le_add ?_
    (div_le_div_of_nonneg_right ((h.bounded n).rest_cap b) ht.le)) le_rfl)
  exact mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right
    ((h.bounded n).rest b) ((S n).dev_nn _ _)) (by norm_num)) ht.le

end Family
end ThreeSat.Survey

