module
public import ThreeSat.Network.Loss
import all ThreeSat.Network.Loss
public import ThreeSat.Network.Shape
import all ThreeSat.Network.Shape
public import ThreeSat.Network.Rebase
import all ThreeSat.Network.Rebase
@[expose] public section


/-! A sufficient condition quantified only over finite input laws,
their finite branching recursions, and channels with arbitrary observations. -/
open Filter Finset ThreeSat.Discrete Real ThreeSat.Matching ThreeSat.Scale ThreeSat.Model
open scoped Classical Topology
noncomputable section

namespace ThreeSat.Network

open ThreeSat.Encode OAI.FixedClauseThreshold

def Plant.Controls (G : Plant) (n m : ℕ) (D : ℝ) :=
  ∀ {M : Type} (L : Bool → Kernel M),
    G.totalMI (G.grow L n true) (G.grow L m false) ≤ D

theorem Plant.Controls.fixed {G : Plant} {n m : ℕ} {D : ℝ} (h : G.Controls n m D) :
    G.model.FixedBound (G.unit * D) := by
  apply Channel.Bound.fixed
  intro ε he
  refine ⟨n,m,fun A => ?_⟩
  erw [G.expansion]
  exact (mul_le_mul_of_nonneg_left (h _) G.unit_pos.le).trans (le_add_of_nonneg_right he.le)

def Criterion (r : ℝ) :=
  ∀ δ : ℝ, 0 < δ → ∃ (G : Plant) (w : Decision) (k n m : ℕ) (D : ℝ),
    Canonical G.toFrame ∧ Responsible G w ∧ |G.ratio - r| < δ ∧
    G.penalty + D < δ ∧ G.loss w k < δ ∧ G.Controls n m D

theorem Criterion.finite {r : ℝ} (h : Criterion r) : FiniteCriterion r := by
  intro δ hδ
  obtain ⟨G,w,k,n,m,D,hc,hw,hr,hp,hl,hf⟩ := h δ hδ
  have he : Tendsto blank (𝓝[>] 0) (𝓝 0) := by
    have hc : ContinuousAt blank 0 := by unfold blank; fun_prop (disch := norm_num)
    simpa [blank] using hc.tendsto.mono_left (nhdsWithin_le_nhds (s := Set.Ioi 0))
  obtain ⟨u,hu,hs⟩ := ((show ∀ᶠ u in 𝓝[>] (0:ℝ), u ∈ Set.Ioo (0:ℝ) 1 from
    Ioo_mem_nhdsGT zero_lt_one).and
    (he.eventually (gt_mem_nhds (sub_pos.mpr hp)))).exists
  refine ⟨G.model,G.format,G.actions w,k,u,G.unit*D,Plant.readable hc,G.protected_w hw,
    hf.fixed,hu,?_,?_,?_⟩
  · rw [G.v_mass,G.c_mass,mul_comm r,← mul_sub,abs_mul,abs_of_pos G.unit_pos,mul_comm δ]
    exact mul_lt_mul_of_pos_left hr G.unit_pos
  · rw [G.cost hc,G.v_mass,← mul_add,mul_comm δ]
    exact mul_lt_mul_of_pos_left (by linarith only [hs]) G.unit_pos
  · rw [G.score_eq,G.v_mass,mul_comm δ]
    exact mul_lt_mul_of_pos_left hl G.unit_pos

theorem Criterion.lower {r : ℝ} (h : Criterion r) : r ≤ limitingCenter 3 := h.finite.lower

theorem Criterion.below {r : ℝ} (h : Criterion r) : SatisfiableBelow r := h.finite.below

end ThreeSat.Network

