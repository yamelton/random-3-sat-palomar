module
public import ThreeSat.Local.Rounds
import all ThreeSat.Local.Rounds
@[expose] public section


/-! A purely binary information bound for finite approximants suffices. -/
open Filter Finset ThreeSat.Discrete Real ThreeSat.Matching ThreeSat.Scale ThreeSat.Model
open scoped Classical Topology
noncomputable section

namespace ThreeSat.Network

variable {M : Type}

open Plant
variable {B η : ℝ} {G : Plant} {H : Advice}

open OAI.FixedClauseThreshold

def LocalCriterion (r : ℝ) :=
  ∃ B : ℝ, 0 < B ∧ ∀ a : ℝ, 0 < a → ∃ k : ℕ, ∀ η : ℝ, 0 < η →
    ∃ (G : Plant) (w : Decision) (H : Advice),
      Canonical G.toFrame ∧ Responsible G w ∧ Blind w ∧ Twins H w ∧ Accurate G H B η ∧
      |G.ratio - r| ≤ a ∧ G.penalty ≤ a ∧ G.avg true (demand H w k) ≤ a ∧ BinaryBound G H a

def toll (B τ a η z : ℝ) :=
  a + (a + (B * τ + 2*B*logCharge τ * ((z + a) + modulus B η (z + a))))

def small (B δ τ a η z : ℝ) :=
  a < δ ∧ toll B τ a η z < δ ∧ B * (a + (z + η)) < δ

theorem sufficient {B δ : ℝ} (hd : 0 < δ) :
    ∃ τ ∈ Set.Ioc (0:ℝ) 1, ∃ a : ℝ, 0 < a ∧
      ∀ k : ℕ, ∃ η : ℝ, 0 < η ∧ small B δ τ a η (budgetAt B η k) := by
  have hc : Continuous (fun x : ℝ => B*x) := by fun_prop
  have hτ := (hc.tendsto 0).eventually (gt_mem_nhds (show B*0 < δ by simpa using hd))
  obtain ⟨τ,hτ,hh⟩ := ((show ∀ᶠ u in 𝓝[>] (0:ℝ), u ∈ Set.Ioc (0:ℝ) 1 from
    Ioc_mem_nhdsGT zero_lt_one).and (hτ.filter_mono nhdsWithin_le_nhds)).exists
  have he : Continuous (fun a => toll B τ a 0 0) := by unfold toll modulus; fun_prop
  have hv : ∀ᶠ a in 𝓝 (0:ℝ), small B δ τ a 0 0 :=
    (gt_mem_nhds hd).and (((he.tendsto 0).eventually
      (gt_mem_nhds (show toll B τ 0 0 0 < δ by simpa [toll,modulus] using hh))).and
       ((show Continuous (fun x : ℝ => B*(x+(0+0))) by fun_prop).tendsto 0 |>.eventually
         (gt_mem_nhds (by simpa using hd))))
  obtain ⟨a,ha,hs⟩ := ((show ∀ᶠ a in 𝓝[>] (0:ℝ), 0 < a from self_mem_nhdsWithin).and
    (hv.filter_mono nhdsWithin_le_nhds)).exists
  refine ⟨τ,hτ,a,ha,fun k => ?_⟩
  have hc₁ : Continuous (fun z => toll B τ a z (budgetAt B z k)) := by
    unfold toll modulus
    fun_prop
  have hc₂ : Continuous (fun z => B*(a+(budgetAt B z k+z))) := by fun_prop
  have hu : ∀ᶠ z in 𝓝 (0:ℝ), small B δ τ a z (budgetAt B z k) :=
    (Eventually.of_forall fun _ => hs.1).and (((hc₁.tendsto 0).eventually
        (gt_mem_nhds (by simpa only [budget_zero] using hs.2.1))).and
      ((hc₂.tendsto 0).eventually (gt_mem_nhds (by simpa only [budget_zero] using hs.2.2))))
  exact ((show ∀ᶠ z in 𝓝[>] (0:ℝ), 0 < z from self_mem_nhdsWithin).and
    (hu.filter_mono nhdsWithin_le_nhds)).exists

theorem LocalCriterion.network {r : ℝ} (h : LocalCriterion r) : Criterion r := by
  intro δ hδ
  obtain ⟨B,_,hB⟩ := h
  obtain ⟨τ,hτ,a,ha,hs⟩ := sufficient (B := B) hδ
  obtain ⟨k,hk⟩ := hB a ha
  obtain ⟨η,hη,hd,hc,hl⟩ := hs k
  obtain ⟨G,w,H,hg,hw,hb,ht,he,hr,hp,hm,hu⟩ := hk η hη
  refine ⟨G,w,k,_,_,_,hg,hw,hr.trans_lt hd,?_,(he.food hb hm).trans_lt hl,
    he.controlled hτ ht hm hu⟩
  exact lt_of_le_of_lt (add_le_add hp le_rfl) hc

theorem LocalCriterion.lower {r : ℝ} (h : LocalCriterion r) : r ≤ limitingCenter 3 :=
  h.network.lower
theorem LocalCriterion.below {r : ℝ} (h : LocalCriterion r) : SatisfiableBelow r :=
  h.network.below

end ThreeSat.Network

