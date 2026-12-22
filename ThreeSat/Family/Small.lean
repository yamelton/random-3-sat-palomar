module
public import ThreeSat.Family.Limits
import all ThreeSat.Family.Limits
@[expose] public section


/-! Vanishing local errors along the chosen sequence. -/
open Filter Finset ThreeSat.Discrete Real ThreeSat.Network
open scoped Classical Topology
noncomputable section

namespace ThreeSat.Survey

open ThreeSat.Path

namespace Family
variable {r B τ : ℝ} {S : ℕ → Scheme} (h : Family S r B τ)
include h

theorem mean {b : Bool} (A : ℕ → Law Board)
    (hg : ∀ n a, 0 < (A n).atom a → Good b a)
    (hu : ∀ n, (A n).E (fun a => (5:ℝ)^a.n) ≤ B) :
    Vanishes (fun n => (A n).E ((S n).surprise b n)) := by
  refine Vanishes.sublinear B (((h.deviations (!b)).scale B).scale 2)
    (fun _ => Law.E_nonneg _ fun _ => Law.E_nonneg _ fun _ => (Law.tv_range _ _).1)
    (fun t ht => Eventually.of_forall fun n => ?_)
  refine (Law.E_mono_pos (A n) (fun a ha =>
    (S n).surprise_bound n (hg n a ha) ht)).trans ?_
  rw [Law.E_add,Law.E_scale,Law.E_scale,Law.E_mul,Law.E_div]
  refine add_le_add (mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left
    (mul_le_mul_of_nonneg_right ?_ ((S n).dev_nn _ _)) (by norm_num)) ht.le)
    (div_le_div_of_nonneg_right ?_ ht.le)
  · exact (Law.E_mono (A n) fun a => (power_controls a.n).1).trans (hu n)
  exact (Law.E_mono _ fun _ => pow_le_pow_left₀ ((S n).cap_nn _) ((h.bounded n).cap _) _).trans
    (hu n)

theorem pointed (b : Bool) :
    Vanishes (fun n => ((S n).tip b).E (fun v => (S n).surprise b n v.board)) := by
  apply h.mean (fun n => ((S n).tip b).map Focus.board)
  · intro n a ha
    obtain ⟨v,hv,rfl⟩ := (Law.atom_map_pos _ _ _).mp ha
    exact (Ready.of_tip hv).good
  exact fun n => (h.bounded n).given b

theorem stars (b : Bool) : Vanishes (fun n => (S n).starErr b n) := by
  have hh := h.mean (b := b) (fun n => (S n).vertex b)
    (fun n a ha e => (S n).three a (e ▸ ha)) (fun n => (h.bounded n).usual b)
  refine (((h.bills b).scale B).plus hh).le (fun _ =>
    Law.E_nonneg _ fun _ => (Law.tv_range _ _).1) ?_
  exact fun n => ((S n).star_bound b n).trans (add_le_add (mul_le_mul_of_nonneg_right
    ((h.bounded n).intensity b) (Law.E_nonneg _ fun _ =>
    Law.E_nonneg _ fun _ => (Law.tv_range _ _).1)) le_rfl)

theorem links : Vanishes (fun n => (S n).linkErr n) := by
  refine (((h.deviations true).times 5).plus ((h.deviations false).times 5)).le
    (fun _ => Law.E_nonneg _ fun _ => (Law.tv_range _ _).1) ?_
  exact fun n => ((S n).link_bound n).trans (add_le_add
    (mul_le_mul_of_nonneg_left ((h.bounded n).cap _) ((S n).dev_nn _ _))
    (mul_le_mul_of_nonneg_left ((h.bounded n).cap _) ((S n).dev_nn _ _)))

theorem inside (b : Bool) :
    Vanishes (fun n => ((S n).build n).localError ((S n).H n) b) := by
  refine (((h.edits b).plus ((h.pointed b).plus ((h.spread b).times 5))).scale 2).le
    (fun _ => Law.E_nonneg _ fun _ => (Law.tv_range _ _).1) ?_
  exact fun n => ((S n).local_bound b n).trans (mul_le_mul_of_nonneg_left (add_le_add le_rfl
    (add_le_add le_rfl (mul_le_mul_of_nonneg_left ((h.bounded n).cap _) (Law.E_nonneg _ fun _ =>
      Law.E_nonneg _ fun _ => abs_nonneg _)))) (by norm_num))

theorem fixed_depth (b : Bool) (d : ℕ) :
    Vanishes (fun n => ((S n).build n).term ((S n).H n) b d) := by
  refine Vanishes.sublinear (2*B^d) ((h.inside b).scale 2)
    (fun n => Plant.term_nn _ _ _ _) ?_
  intro t ht
  filter_upwards [eventually_ge_atTop d] with n hn
  exact (((S n).build n).near ((h.bounded n).children) ((S n).H n) b hn ht).trans_eq
    (by ring)

end Family
end ThreeSat.Survey

