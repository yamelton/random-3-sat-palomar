module
public import ThreeSat.Distinct
import all ThreeSat.Distinct
@[expose] public section


/-! Equivalent threshold conventions. Any sequence of clause counts
with a limiting density strictly on one side has the same limit. -/
open OAI.FixedClauseThreshold Filter Set
open scoped Topology

namespace ThreeSat

variable {r s : ℝ}

theorem IsThreshold.le (h : IsThreshold r) (g : IsThreshold s) : r ≤ s := by
  by_contra! hlt
  obtain ⟨c,hl,hu⟩ := exists_between hlt
  exact one_ne_zero (tendsto_nhds_unique (h.2.1 c (g.1.trans hl).le hu) (g.2.2 c hl))

theorem IsThreshold.unique (h : IsThreshold r) (g : IsThreshold s) : r = s :=
  le_antisymm (h.le g) (g.le h)

/-- The density of the sequence of clause counts. -/
def Density (m : ℕ → ℕ) (c : ℝ) :=
  Tendsto (fun n : ℕ => (m n : ℝ) / n) atTop (𝓝 c)

variable {m : ℕ → ℕ} {c : ℝ}

theorem Density.nonneg (hc : Density m c) : 0 ≤ c :=
  ge_of_tendsto hc (Eventually.of_forall fun _ => by positivity)

theorem Density.below (hc : Density m c) (h : c < r) :
    ∀ᶠ n : ℕ in atTop, m n ≤ ⌊r * n⌋₊ := by
  filter_upwards [hc.eventually (gt_mem_nhds h),eventually_ge_atTop (1:ℕ)] with n hr hn
  have hn' : 0 < (n:ℝ) := by exact_mod_cast hn
  exact Nat.le_floor ((div_lt_iff₀ hn').mp hr).le

theorem Density.above (hc : Density m c) (h : r < c) (hr : 0 ≤ r) :
    ∀ᶠ n : ℕ in atTop, ⌊r * n⌋₊ ≤ m n := by
  filter_upwards [hc.eventually (lt_mem_nhds h),eventually_ge_atTop (1:ℕ)] with n ht hn
  have hn' : 0 < (n:ℝ) := by exact_mod_cast hn
  exact_mod_cast (Nat.floor_le (mul_nonneg hr hn'.le)).trans ((lt_div_iff₀ hn').mp ht).le

theorem IsThreshold.sequence_below (h : IsThreshold r) (hc : Density m c) (hl : c < r) :
    Tendsto (fun n => properSATProbability n 3 (m n)) atTop (𝓝 1) := by
  obtain ⟨t,ht,hu⟩ := exists_between hl
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le'
    (h.2.1 t (hc.nonneg.trans ht.le) hu) tendsto_const_nhds ?_
    (Eventually.of_forall fun _ => properSATProbability_le_one ..)
  filter_upwards [hc.below ht,eventually_ge_atTop 3] with n he hn
  exact properSATProbability_antitone hn he

theorem IsThreshold.sequence_above (h : IsThreshold r) (hc : Density m c) (hu : r < c) :
    Tendsto (fun n => properSATProbability n 3 (m n)) atTop (𝓝 0) := by
  obtain ⟨t,ht,hl⟩ := exists_between hu
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le'
    tendsto_const_nhds (h.2.2 t ht)
    (Eventually.of_forall fun _ => properSATProbability_nonneg ..) ?_
  filter_upwards [hc.above hl (h.1.trans ht).le,eventually_ge_atTop 3] with n he hn
  exact properSATProbability_antitone hn he

end ThreeSat
