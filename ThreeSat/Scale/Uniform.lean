module

public import ThreeSat.Scale.Mix
import all ThreeSat.Scale.Mix
@[expose] public section


/-! Uniformity on families of sets over any filter. -/

open Filter ThreeSat.Discrete Real
open scoped Classical Topology
noncomputable section

namespace ThreeSat.Scale

variable {α β γ : Type*} {l : Filter α} {G : α → β → Prop}

def across (l : Filter α) (G : α → β → Prop) : Filter (α × β) :=
  comap Prod.fst l ⊓ principal {p | G p.1 p.2}

theorem eventually_across {p : α × β → Prop} :
    (∀ᶠ z in across l G, p z) ↔ ∀ᶠ i in l, ∀ x, G i x → p (i,x) := by
  rw [across,eventually_inf_principal,eventually_comap]
  constructor
  · intro h
    filter_upwards [h] with i hi x hx
    exact hi (i,x) rfl hx
  · intro h
    filter_upwards [h] with i hi z hz
    rcases z with ⟨j,x⟩
    change j = i at hz
    subst i
    exact hi x

theorem across_left (l : Filter α) (G : α → β → Prop) :
    Tendsto Prod.fst (across l G) l :=
  tendsto_iff_comap.mpr inf_le_left

theorem across_mem (l : Filter α) (G : α → β → Prop) :
    ∀ᶠ z in across l G, G z.1 z.2 :=
  eventually_across.mpr (Eventually.of_forall fun _ _ h => h)

theorem tendsto_mean {P : α → Law β} {f : α → β → ℝ} {a : ℝ}
    (hu : Tendsto (fun z => f z.1 z.2)
      (across l (fun i x => 0 < (P i).atom x)) (𝓝 a)) :
    Tendsto (fun i => (P i).E (f i)) l (𝓝 a) := by
  refine Metric.tendsto_nhds.mpr ?_
  intro ε he
  have H := eventually_across.mp (Metric.tendsto_nhds.mp hu (ε/2) (by positivity))
  filter_upwards [H] with i hi
  rw [Real.dist_eq]
  have hw : (P i).E (f i) - a = (P i).E fun x => f i x - a := by simp
  rw [hw]
  refine lt_of_le_of_lt (((P i).E_abs _).trans ((P i).E_le ?_)) (half_lt_self he)
  intro x hx
  simpa only [Real.dist_eq] using (hi x hx).le

theorem tendsto_mean_cut {P : α → Law β} {f : α → β → ℝ} {r : α → ℝ}
    (hu : Tendsto (fun z => f z.1 z.2) (across l G) (𝓝 0))
    (hf : ∀ᶠ i in l, ∀ x, 0 < (P i).atom x → ¬G i x → |f i x| ≤ r i)
    (ht : Tendsto (fun i => r i * (P i).mass fun x => ¬G i x) l (𝓝 0)) :
    Tendsto (fun i => (P i).E (f i)) l (𝓝 0) := by
  refine Metric.tendsto_nhds.mpr ?_
  intro ε he
  have H := eventually_across.mp (Metric.tendsto_nhds.mp hu (ε/2) (by positivity))
  filter_upwards [H,hf,ht.eventually (gt_mem_nhds (half_pos he))] with i hi hb ht'
  simp only [Real.dist_eq, sub_zero] at hi ⊢
  apply lt_of_le_of_lt ((P i).E_abs _)
  refine lt_of_le_of_lt (b := ε/2 + r i * (P i).mass fun x => ¬G i x) ?_ (by linarith)
  rw [Law.mass,← Law.E_scale,← (P i).E_const (ε/2),← Law.E_add]
  apply Law.E_mono_pos
  intro x hx
  by_cases hg : G i x
  · simpa only [ind_false (not_not.mpr hg),mul_zero,add_zero] using (hi x hg).le
  · rw [ind_true hg,mul_one]
    linarith [hb x hx hg]

end ThreeSat.Scale
