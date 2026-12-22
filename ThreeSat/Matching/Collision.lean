module
public import ThreeSat.Matching.Sampling
import all ThreeSat.Matching.Sampling
@[expose] public section


open Finset Filter Real ThreeSat.Discrete
open scoped Classical Topology
noncomputable section

namespace ThreeSat.Matching
variable {α β ι γ : Type*} [Fintype ι] {l : Filter γ} {N : γ → ℝ}
    {s : γ → ι → ℕ} {S : ι → ℝ} {a : α → ι} {j : Finset α}

theorem collision_limit (hs : Scaled l N s S) (hN : Tendsto N l atTop)
    (hS : 0 ≤ S) (h : ∀ x ∈ j, 0 < S (a x)) :
    Tendsto (fun n => 1 - (ways (s n) (hist a j):ℝ) /
      ∏ x ∈ j, (s n (a x):ℝ)) l (𝓝 0) := by
  have H := hs.ways hN hS (hist a j)
  rw [total_hist,hist_power] at H
  have H' := tendsto_finset_prod j (fun x _ => hs (a x))
  have hp : 0 < ∏ x ∈ j, S (a x) := prod_pos h
  have he := (H.div H' hp.ne').const_sub 1
  rw [div_self hp.ne',sub_self] at he
  refine he.congr' ?_
  filter_upwards [hN.eventually (eventually_gt_atTop 0)] with n hn
  simp only [Pi.div_apply,prod_div_distrib,prod_const,div_div_div_cancel_right₀ (pow_pos hn _).ne']

theorem independent_limit [Nonempty β] {t : γ → Finset β} {r : γ → Edges α β}
    {b : γ → β → ι} (hs : Scaled l N (fun n => hist (b n) (freeR (t n) (r n))) S)
    (hN : Tendsto N l atTop) (hS : 0 ≤ S) (h : ∀ x ∈ j, 0 < S (a x))
    (hf : ∀ᶠ n in l, (partners a (b n) j (t n) (r n)).Nonempty) :
    Tendsto (fun n =>
      ((Law.draw (partners a (b n) j (t n) (r n))).map (assignment j)).tv
        (Law.tensor (fun x => Law.draw (domains a (b n) j (t n) (r n) x)))) l (𝓝 0) := by
  exact tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds
    (collision_limit hs hN hS h)
    (Eventually.of_forall fun _ => (Law.tv_range _ _).1) (hf.mono fun _ hn => sample_partners hn)

end ThreeSat.Matching
