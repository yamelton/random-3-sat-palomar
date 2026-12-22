module
public import ThreeSat.Matching.Public
import all ThreeSat.Matching.Public
public import ThreeSat.Law.Display
import all ThreeSat.Law.Display
@[expose] public section


/-!
A one-edge edit can be coupled while keeping all hidden labels and all
revelations. The entropy cost is logarithmic in the number of sockets.
-/

open Finset ThreeSat.Discrete Real
open scoped Classical
noncomputable section

namespace ThreeSat.Matching

variable {α β ι Ω J K : Type*}

theorem edit_entropy {Γ Δ : Type*} (P : Law Ω) (g : Ω → Γ) (h : Ω → Δ)
    (e : Ω → J) (s : Finset J) (hs : ∀ x, 0 < P.atom x → e x ∈ s)
    (he : ∀ x y, 0 < P.atom x → 0 < P.atom y → e x = e y → (g x = g y ↔ h x = h y)) :
    |P.entropy g - P.entropy h| ≤ log s.card := by
  have H := P.entropy_congr (fun x => (g x,e x)) (fun x => (h x,e x)) (by
    intro x y hx hy
    by_cases hxy : e x = e y
    · simp [hxy,he x y hx hy hxy]
    · simp [hxy])
  rw [P.chain,P.chain] at H
  have hh : P.entropy e ≤ log s.card := by
    apply Law.H_le_log
    intro i hi
    obtain ⟨x,hx,rfl⟩ := (P.atom_map_pos e i).mp ((Law.mem _ i).mp hi)
    exact hs x hx
  exact abs_le.mpr ⟨by linarith only [H,hh,P.condH_le g e,P.condH_nn h e],
    by linarith only [H,hh,P.condH_le h e,P.condH_nn g e]⟩

variable [Fintype ι] [Nonempty α] [Nonempty β] {P : Law Ω} {a : Ω → α → ι} {b : Ω → β → ι}
    {s : Finset α} {t : Finset β} {m : ι → ℕ} {i : ι}

def install (P : Law Ω) (a : Ω → α → ι) (b : Ω → β → ι) (s : Finset α) (t : Finset β)
    (m : ι → ℕ) (i : ι) :=
  (graph P a b s t m).joint fun g => Law.draw (choices (a g.1) (b g.1) s t i g.2)

def build (z : (Ω × Edges α β) × (α × β)) := (z.1.1,insert z.2 z.1.2)

omit [Fintype ι] in
theorem install_old :
    (install P a b s t m i).map Prod.fst = graph P a b s t m := Law.joint_fst _ _

theorem install_new (hf : Feasible P a b s t (m + unitCount i)) :
    (install P a b s t m i).map build = graph P a b s t (m + unitCount i) := by
  apply Law.ext
  intro f
  simp only [install,graph,Law.E_map,Law.E_joint,build]
  apply P.E_congr_pos
  intro x hx
  have H := edge_deletion (exists_batch.mpr (hf x hx))
  have he := congrArg (fun Q => Law.E Q (fun y => f (x,y.1))) H
  simpa only [Law.E_joint,Law.E_const,Law.E_bind,Law.E_map] using he.symm

omit [Fintype ι] [Nonempty α] [Nonempty β] in
theorem Feasible.weaken (hf : Feasible P a b s t (m + unitCount i)) :
    Feasible P a b s t m := by
  intro x hx
  obtain ⟨h₁,h₂⟩ := hf x hx
  exact ⟨le_trans le_self_add h₁,le_trans le_self_add h₂⟩

omit [Fintype ι] [Nonempty α] [Nonempty β] in
theorem choice_possible {x : Ω} {r : Edges α β} (hf : Feasible P a b s t (m + unitCount i))
    (hx : 0 < P.atom x) (h : Fills (a x) (b x) s t m r) :
    (choices (a x) (b x) s t i r).Nonempty := by
  obtain ⟨ha,hb⟩ := hf x hx
  have h₁ : m i < hist (a x) s i := by simpa [unitCount,Nat.succ_le_iff] using ha i
  have h₂ : m i < hist (b x) t i := by simpa [unitCount,Nat.succ_le_iff] using hb i
  rw [← card_pos,h.options]
  exact Nat.mul_pos (Nat.sub_pos_of_lt h₁) (Nat.sub_pos_of_lt h₂)

theorem install_support (hf : Feasible P a b s t (m + unitCount i))
    (z) (hz : 0 < (install P a b s t m i).atom z) :
    z.2 ∈ s ×ˢ t ∧ z.2 ∉ z.1.2 := by
  obtain ⟨⟨x,r⟩,e⟩ := z
  rw [install,Law.joint_atom,mul_pos_iff] at hz
  obtain ⟨hr,he⟩ := hz.resolve_right fun h => (Law.atom_nn _ _).not_gt h.1
  obtain ⟨hx,h⟩ := (graph_pos hf.weaken _ _).mp hr
  have H := (mem_choices.mp ((Law.draw_pos (choice_possible hf hx h) _).mp he)).1
  obtain ⟨hl,ht⟩ := mem_product.mp H
  exact ⟨mem_product.mpr ⟨(mem_sdiff.mp hl).1,(mem_sdiff.mp ht).1⟩,fresh H⟩

theorem single_visible (hf : Feasible P a b s t (m + unitCount i))
    (f : Ω → J) :
    |(graph P a b s t (m + unitCount i)).entropy (fun z => (z.2,f z.1)) -
      (graph P a b s t m).entropy (fun z => (z.2,f z.1))| ≤ log (s ×ˢ t).card := by
  rw [← install_new hf,← install_old (i := i)]
  let Q := install P a b s t m i
  apply edit_entropy Q (fun z => (insert z.2 z.1.2,f z.1.1)) (fun z => (z.1.2,f z.1.1))
    Prod.snd _ (fun z hz => (install_support hf z hz).1)
  intro x y hx hy he
  simp only [Prod.mk.injEq,he]
  refine and_congr_left' ?_
  have h₀ := (install_support hf x hx).2
  have h₁ := (install_support hf y hy).2
  rw [he] at h₀
  refine ⟨fun h => ?_,fun h => by rw [h]⟩
  have hu := congrArg (fun r : Edges α β => r.erase y.2) h
  simpa only [erase_insert h₀,erase_insert h₁] using hu

end ThreeSat.Matching
