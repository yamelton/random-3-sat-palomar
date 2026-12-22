module
public import ThreeSat.Model.Totals
import all ThreeSat.Model.Totals
public import ThreeSat.Model.Flip
import all ThreeSat.Model.Flip
@[expose] public section


/-! Each tuple is counted once. Each match occurs in the two
endpoint totals and is subtracted once by the edge deletion. -/

open Filter Finset ThreeSat.Discrete Real ThreeSat.Matching ThreeSat.Scale
open scoped Classical Topology
noncomputable section

namespace ThreeSat.Model

namespace Template
variable (T : Template)


abbrev Change := T.Star ⊕ T.flip.Star ⊕ T.UnitEdge
def primary : T.Change → T.C := Sum.elim (fun j => T.l j.2.1)
  (Sum.elim (fun j => T.flip.l j.2.1) (fun j => T.e j.2))
def steps : T.Change → T.Profile := Sum.elim (fun j => T.extra (T.L.removed j.2))
  (Sum.elim (fun j => T.flip.extra (T.flip.L.removed j.2)) (fun _ => 0))
def weight (G : T.Profile → Prop) : T.Change → T.Profile → ℝ :=
  Sum.elim (T.posStar G) (Sum.elim (T.flip.posStar G) (fun j x => - T.posEdge G j x))

variable {G : T.Profile → Prop} {x : T.Profile}

theorem left_sum (hx : G x) (hs : T.slack x) (ho : T.holes x) (c : T.C) :
    ∑ j, T.posStar G j x * (T.jump j.2 c:ℝ) =
    (∑ u, T.n x u * (unitCount (T.l u) c:ℝ)) +
    (∑ i, T.m x i * (unitCount (T.e i) c:ℝ)) := by
  simp only [jump,inc,Pi.add_apply,Nat.cast_add,mul_add,sum_add_distrib]
  rw [T.vertex_total hx hs ho (fun u => (unitCount (T.l u) c:ℝ)),add_comm]
  congr 1
  rcases T.coord_cases c with (⟨u,rfl⟩|⟨v,rfl⟩|⟨i,rfl⟩)
  · simp only [extra_l]
    simp [unitCount,e,l]
  · simp only [extra_r]
    simp [unitCount,e,r]
  · simp only [extra_e,T.vertex_pairs hx hs ho]
    simp [unitCount,e]

theorem right_sum (hx : G x) (hs : T.slack x) (ho : T.flip.holes x) (c : T.C) :
    ∑ j, T.flip.posStar G j x * (T.flip.jump j.2 c:ℝ) =
    (∑ u, T.k x u * (unitCount (T.r u) c:ℝ)) +
    (∑ i, T.m x i * (unitCount (T.e i) c:ℝ)) :=
  T.flip.left_sum hx ((T.flip_slack _).mpr hs) ho c

theorem unit_sum (x : T.Profile) (c : T.C) :
    (∑ u, T.n x u * (unitCount (T.l u) c:ℝ)) +
    (∑ u, T.k x u * (unitCount (T.r u) c:ℝ)) +
    (∑ i, T.m x i * (unitCount (T.e i) c:ℝ)) = x c := by
  rcases T.coord_cases c with (⟨u,rfl⟩|⟨v,rfl⟩|⟨i,rfl⟩) <;>
    simp [unitCount,n,m,k,e,l,r]

theorem balance (hx : G x) (hs : T.slack x) (ho : T.holes x) (ho' : T.flip.holes x) :
    balanced (T.weight G) T.primary T.steps x := by
  intro c
  rw [Fintype.sum_sum_type,Fintype.sum_sum_type]
  change (∑ j, T.posStar G j x * (T.jump j.2 c:ℝ)) +
      ((∑ j, T.flip.posStar G j x * (T.flip.jump j.2 c:ℝ)) +
      ∑ j, -T.posEdge G j x * (inc (T.e j.2) 0 c:ℝ)) = _
  rw [T.left_sum hx hs ho,T.right_sum hx hs ho']
  simp only [inc_zero,neg_mul,sum_neg_distrib]
  rw [T.edge_total hx hs (fun i => (unitCount (T.e i) c:ℝ))]
  linarith only [T.unit_sum x c]

theorem steps_pos {j : T.Change} {c : T.C} (h : 0 < T.steps j c) : ∃ i, c = T.e i := by
  rcases j with j|j|j
  · exact T.extra_pos h
  · exact T.flip.extra_pos h
  · exact False.elim (Nat.lt_irrefl _ h)

def mainCost (G : T.Profile → Prop) (h : T.Profile → ℝ) :=
  bundle (T.weight G) T.primary T.steps h

def itemRate {ε : ℝ} (he : ε ∈ Set.Ioo (0:ℝ) 1) : T.Change → ℝ :=
  Sum.elim (fun j => T.L.mass j.1 * (T.L.rows he j.1).atom j.2)
    (Sum.elim (fun j => T.R.mass j.1 * (T.R.rows he j.1).atom j.2)
      (fun j => -((1-ε)*T.P.mass j.1 * (T.P.prior j.1).atom j.2)))

namespace Runs
variable {T} {W : Window T.C} {ε : ℝ} (h : T.Runs W ε)
include h

theorem weight (j : T.Change) :
    W.close (fun b => T.weight (W.keep b) j) (T.itemRate h.range j) := by
  rcases j with j|j|j
  · exact h.vertex_close (fun _ => Law.pure []) _ _
  · exact h.flip.vertex_close (fun _ => Law.pure []) _ _
  · have H := h.edge_close (fun _ => Law.pure []) j.1 j.2
    refine ⟨?_,?_⟩
    · refine H.1.flip.cong ?_
      apply Eventually.of_forall
      intro z
      exact (neg_div _ _).symm
    · filter_upwards [H.2] with b hb x hx
      exact (congrArg Neg.neg (hb x hx)).trans neg_zero

theorem balanced :
    ∀ᶠ z in W.region, Scale.balanced (T.weight (W.keep z.1)) T.primary T.steps z.2 := by
  filter_upwards [W.mem,h.scales.slack,h.scales.holes,h.scales.flip.holes] with z hz hs ho ho'
  exact T.balance hz hs ho ho'

theorem linearize (I : ℕ → T.Indices) (hb : Window.bounded (fun b => T.H (I b) b)) :
    Tendsto (fun b => T.derivative W I b -
      (W.weights b).E (T.mainCost (W.keep b) (T.H (I b) b)) / W.N b) atTop (𝓝 0) := by
  have H := W.linearize hb T.primary T.steps (fun b => T.weight (W.keep b)) (T.itemRate h.range)
    h.weight (by
      intro j c hc
      obtain ⟨i,rfl⟩ := T.steps_pos hc
      exact h.tame I i) h.balanced
  simpa only [derivative,mainCost,sub_div] using H

end Runs

end Template
end ThreeSat.Model
