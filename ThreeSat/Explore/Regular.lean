module
public import ThreeSat.Explore.Desk
import all ThreeSat.Explore.Desk
@[expose] public section


/-! Scale invariance of the matching pools after a bounded exposure. -/
open Filter Finset ThreeSat.Discrete Real ThreeSat.Matching ThreeSat.Scale ThreeSat.Model
open scoped Classical Topology
noncomputable section

namespace ThreeSat.Explore

variable {P : Palette} {L R : Face P}

variable {α β : Type} {l : Filter α} {l' : Filter β} {N : α → ℝ}
    {d : α → Desk L R} {p : α → L.Port} {q : α → R.Port} {i : P.I}


structure Regular (l : Filter α) (N : α → ℝ) (d : α → Desk L R) : Prop where
  top : Tendsto N l atTop
  ok : ∀ᶠ z in l, (d z).OK
  nodesL : Scaled l N (fun z => (d z).l.actors) L.d
  nodesR : Scaled l N (fun z => (d z).r.actors) R.d
  poolL : Scaled l N (fun z => (d z).l.bins) P.e
  poolR : Scaled l N (fun z => (d z).r.bins) P.e
  counts : Scaled l N (fun z => (d z).m) P.e

theorem single_scale {I : Type} {s : α → I → ℕ} {S : I → ℝ}
    (hN : Tendsto N l atTop) (hs : Scaled l N s S) (i : I) (hS : 0 ≤ S i) :
    Tendsto (fun z => ((s z i - 1 : ℕ):ℝ) / N z) l (𝓝 (S i)) := by
  simpa only [Nat.cast_one,sub_zero] using
    tsub_scale (v := fun _ => 1) hN (hs i) (hN.const_div_atTop (1:ℕ)) hS

theorem scale_erase {A I : Type} [DecidableEq A] {s : α → Finset A} {a : α → A → I}
    {S : I → ℝ} (hN : Tendsto N l atTop)
    (hs : Scaled l N (fun z => hist (a z) (s z)) S) (hp : ∀ i, 0 < S i) (v : α → A) :
    Scaled l N (fun z => hist (a z) ((s z).erase (v z))) S := by
  intro i
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le'
    (single_scale hN hs i (hp i).le) (hs i) ?_ ?_
  · filter_upwards [hN.eventually (eventually_gt_atTop 0)] with z hz
    refine div_le_div_of_nonneg_right (Nat.cast_le.mpr ?_) hz.le
    by_cases h : v z ∈ s z
    · have he := erase_hist (a z) h i
      split at he <;> omega
    · rw [erase_eq_of_notMem h]
      omega
  · filter_upwards [hN.eventually (eventually_gt_atTop 0)] with z hz
    exact div_le_div_of_nonneg_right (Nat.cast_le.mpr (hist_mono _ (erase_subset _ _) i)) hz.le

namespace Regular
variable (h : Regular l N d)
include h

theorem comp {f : β → α} (hf : Tendsto f l' l) : Regular l' (N ∘ f) (d ∘ f) :=
  ⟨h.top.comp hf,hf.eventually h.ok,fun i => (h.nodesL i).comp hf,
    fun i => (h.nodesR i).comp hf,fun i => (h.poolL i).comp hf,
    fun i => (h.poolR i).comp hf,fun i => (h.counts i).comp hf⟩

theorem flip : Regular l N (fun z => (d z).flip) :=
  ⟨h.top,h.ok.mono (fun _ hz => hz.flip),h.nodesR,h.nodesL,h.poolR,h.poolL,h.counts⟩

theorem active (i : P.I) : ∀ᶠ z in l, 0 < (d z).m i :=
  (Encode.int_top h.top (P.active i).1 (h.counts i)).eventually (eventually_gt_atTop 0)

theorem large (y : L.X) : ∀ᶠ z in l, 0 < (d z).l.actors y :=
  (Encode.int_top h.top (L.active y).1 (h.nodesL y)).eventually (eventually_gt_atTop 0)

theorem price_limit (y : L.X) (i : P.I) :
    Tendsto (fun z => (d z).price i * ((d z).l.actors y:ℝ)) l (𝓝 (L.d y/P.e i)) := by
  have he := (P.active i).1
  have hu := ((h.counts i).mul (h.nodesL y)).div ((h.poolL i).mul (h.poolR i))
    (mul_pos he he).ne'
  rw [mul_div_mul_left _ _ he.ne'] at hu
  refine hu.congr' ?_
  filter_upwards [h.top.eventually (eventually_gt_atTop 0)] with z hz
  rw [Pi.div_apply,div_mul_div_comm,div_mul_div_comm,div_div_div_cancel_right₀ (mul_pos hz hz).ne',
    Desk.price,div_mul_eq_mul_div]

theorem commit (hh : ∀ᶠ z in l, p z ∈ (d z).l.pool ∧ q z ∈ (d z).r.pool ∧
    (d z).l.color (p z) = i ∧ (d z).r.color (q z) = i) :
    Regular l N (fun z => (d z).commit (p z) (q z) i) := by
  refine ⟨h.top,?_,scale_erase h.top h.nodesL (fun y => (L.active y).1) (fun z => (p z).1),
    scale_erase h.top h.nodesR (fun y => (R.active y).1) (fun z => (q z).1),
    scale_erase h.top h.poolL (fun j => (P.active j).1) p,
    scale_erase h.top h.poolR (fun j => (P.active j).1) q,?_⟩
  · filter_upwards [hh,h.ok] with z hz ho
    exact ho.commit hz.1 hz.2.1 hz.2.2.1 hz.2.2.2
  · intro j
    by_cases he : i = j
    · subst j
      simpa only [Desk.commit,Pi.sub_apply,unitCount,if_pos rfl] using!
        single_scale h.top h.counts i (P.active i).1.le
    · simpa only [Desk.commit,Pi.sub_apply,unitCount,if_neg he,tsub_zero] using h.counts j

end Regular
end ThreeSat.Explore
