module
public import ThreeSat.Matching.Slices
import all ThreeSat.Matching.Slices
@[expose] public section


/-!
The joint law of marks and a graph. The marks may be dependent.
A change in their law and the matching disintegration compose exactly.
-/

open Finset ThreeSat.Discrete Real
open scoped Classical
noncomputable section

namespace ThreeSat.Matching

variable {α β ι κ Ω : Type*}

def graph (P : Law Ω) (a : Ω → α → ι) (b : Ω → β → ι)
    (s : Finset α) (t : Finset β) (m : ι → ℕ) :=
  P.joint fun x => Law.draw (batch (a x) (b x) s t m)

def Feasible (P : Law Ω) (a : Ω → α → ι) (b : Ω → β → ι)
    (s : Finset α) (t : Finset β) (m : ι → ℕ) :=
  ∀ x, 0 < P.atom x → m ≤ hist (a x) s ∧ m ≤ hist (b x) t

variable [Fintype ι] {P Q : Law Ω} {a : Ω → α → ι} {b : Ω → β → ι}
    {s u j : Finset α} {t : Finset β} {m : ι → ℕ} {i : ι}

theorem graph_pos (h : Feasible P a b s t m) (x : Ω) (r : Edges α β) :
    0 < (graph P a b s t m).atom (x,r) ↔ 0 < P.atom x ∧ Fills (a x) (b x) s t m r := by
  rw [graph,Law.joint_atom]
  have h₀ := P.atom_nn x
  by_cases hx : 0 < P.atom x
  · rw [mul_pos_iff_of_pos_left hx,Law.draw_pos (exists_batch.mpr (h x hx)),mem_batch,
      and_iff_right hx]
  · simp [le_antisymm (le_of_not_gt hx) h₀]

structure Removes (P Q : Law Ω) (a : Ω → α → ι) (b : Ω → β → ι)
    (s u : Finset α) (t : Finset β) (E : Ω → Prop) (g : Ω → Ω)
    (w : ℝ) (z : α → ι) (T : ι → ℕ) : Prop where
  label : P.Slice E g w Q
  old : ∀ x, 0 < P.atom x → E x → ∀ v ∈ s, a x v = a (g x) v
  other : ∀ x, 0 < P.atom x → E x → ∀ v ∈ t, b x v = b (g x) v
  colour : ∀ x, 0 < P.atom x → E x → ∀ v ∈ u, a x v = z v
  count : ∀ x, 0 < P.atom x → hist (a x) (s ∪ u) = T

theorem graph_cut {g : Ω → Ω} {E : Ω → Prop} {w : ℝ} {z : α → ι} {T : ι → ℕ}
    (h : Removes P Q a b s u t E g w z T) (hf : Feasible P a b (s ∪ u) t m)
    (hd : Disjoint s u) (hj : j ⊆ u) (hm : hist z j ≤ m) :
    (graph P a b (s ∪ u) t m).Slice (fun y => E y.1 ∧ pattern u y.2 = j)
      (fun y => ((g y.1,far u y.2),near u y.2)) (w * chance T m (hist z u) (hist z j))
      ((graph Q a b s t (m - hist z j)).joint (fun y => Law.draw (partners z (b y.1) j t y.2))) := by
  let M := fun y : Ω =>
    (Law.draw (batch (a y) (b y) s t (m-hist z j))).joint (fun r => Law.draw (partners z (b y) j t r))
  have hk (x : Ω) (hx : 0 < P.atom x) (he : E x) :
      (Law.draw (batch (a x) (b x) (s ∪ u) t m)).Slice (fun r => pattern u r = j)
        (fun r => (far u r,near u r)) (chance T m (hist z u) (hist z j)) (M (g x)) := by
    have hc := h.colour x hx he
    have hc' (v) (hv : v ∈ j) := hc v (hj hv)
    have h₀ := hist_congr hc'
    have h₁ := cut_slice (exists_batch.mpr (hf x hx)) hd hj (h₀.symm ▸ hm)
    have hp (r : Edges α β) : partners (a x) (b x) j t r = partners z (b (g x)) j t r := by
      rw [partners,partners,h₀]
      exact batch_congr hc' (fun y hy => h.other x hx he _ (mem_sdiff.mp hy).1) _
    rw [h.count x hx,hist_congr hc,h₀,batch_congr (h.old x hx he) (h.other x hx he)] at h₁
    simp_rw [hp] at h₁
    exact h₁
  have H := h.label.lift (M := M) (K := fun x => Law.draw (batch (a x) (b x) (s ∪ u) t m))
    (F := fun _ r => pattern u r = j) (g := fun _ r => (far u r,near u r)) hk
  exact H.project (fun y => ((y.1,y.2.1),y.2.2))

theorem graph_edge [Nonempty α] [Nonempty β] (f : ι → κ) (hf : Feasible P a b s t (m + unitCount i)) :
    ((graph P a b s t (m + unitCount i)).joint
      (fun y => Law.draw (part (f ∘ a y.1) y.2 (f i)))).Slice (fun z => a z.1.1 z.2.1 = i)
      (fun z => ((z.1.1,z.1.2.erase z.2),z.2))
      (((m + unitCount i) i:ℝ)/(collect f (m + unitCount i) (f i)))
      ((graph P a b s t m).joint (fun y => Law.draw (choices (a y.1) (b y.1) s t i y.2))) := by
  intro k
  simp only [graph,Law.E_joint]
  rw [← Law.E_scale]
  apply Law.E_congr_pos
  intro x hx
  exact edge_slice (exists_batch.mpr (hf x hx)) f (fun y => k ((x,y.1),y.2))

end ThreeSat.Matching
