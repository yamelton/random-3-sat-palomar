module
public import ThreeSat.Matching.Remove
import all ThreeSat.Matching.Remove
public import ThreeSat.Matching.Enumeration
import all ThreeSat.Matching.Enumeration
@[expose] public section


/-! The public entropy deficit of a graph at fixed counts. -/

open Finset ThreeSat.Discrete Real
open scoped Classical
noncomputable section

namespace ThreeSat.Matching
variable {α β ι κ Ω : Type*}

def code (a : α → κ) (b : β → κ) (s : Finset α) (t : Finset β) (m : κ → ℕ) :=
  log (batch a b s t m).card

def deficit [Fintype ι] (P : Law Ω) (a : Ω → α → ι) (b : Ω → β → ι) (s : Finset α)
    (t : Finset β) (m : ι → ℕ) (f : ι → κ) (l : α → κ) (r : β → κ) :=
  code l r s t (collect f m) - (graph P a b s t m).entropy Prod.snd
  -- Type and count information is fixed in this definition.

def Visible (P : Law Ω) (a : Ω → α → ι) (b : Ω → β → ι) (s : Finset α)
    (t : Finset β) (f : ι → κ) (l : α → κ) (r : β → κ) :=
  ∀ x, 0 < P.atom x →
    (∀ y ∈ s, f (a x y) = l y) ∧ (∀ y ∈ t, f (b x y) = r y)

variable [Fintype ι] {P : Law Ω} {a : Ω → α → ι} {b : Ω → β → ι}
    {s : Finset α} {t : Finset β} {m : ι → ℕ} {f : ι → κ} {l : α → κ} {r : β → κ}

theorem visible_support (h : Feasible P a b s t m) (hv : Visible P a b s t f l r) :
    ((graph P a b s t m).map Prod.snd).support ⊆ batch l r s t (collect f m) := by
  intro z hz
  obtain ⟨⟨x,g⟩,hp,rfl⟩ := (Law.atom_map_pos _ _ z).mp ((Law.mem _ _).mp hz)
  obtain ⟨hx,hg⟩ := (graph_pos h x g).mp hp
  obtain ⟨hl,hr⟩ := hv x hx
  exact mem_batch.mpr (agrees_on (hg.forget f) hl hr)

theorem deficit_nn (h : Feasible P a b s t m) (hv : Visible P a b s t f l r) :
    0 ≤ deficit P a b s t m f l r :=
  sub_nonneg.mpr (Law.H_le_log _ (visible_support h hv))

theorem deficit_upper [Fintype κ] [Nonempty ι]
    (h : Feasible P a b s t m) (hv : Visible P a b s t f l r) :
    deficit P a b s t m f l r ≤ (s.card + (t.card:ℝ)) * log (Fintype.card ι) := by
  rw [deficit,sub_le_comm]
  apply le_trans _ ((graph P a b s t m).condH_le Prod.fst Prod.snd)
  rw [graph,Law.condH_joint]
  apply P.E_ge
  intro x hx
  have hn := exists_batch.mpr (h x hx)
  obtain ⟨hl,hr⟩ := hv x hx
  rw [Law.draw_H hn,code,← batch_congr (a := f ∘ a x) (b := f ∘ b x) hl hr]
  exact sub_le_comm.mp (public_log hn f)

theorem deficit_KL (h : Feasible P a b s t m) (hv : Visible P a b s t f l r) :
    ((graph P a b s t m).map Prod.snd).KL (Law.draw (batch l r s t (collect f m))) =
    deficit P a b s t m f l r := by
  let R := (graph P a b s t m).map Prod.snd
  let U := batch l r s t (collect f m)
  have he (z) (hz : 0 < R.atom z) : z ∈ U := visible_support h hv ((R.mem _).mpr hz)
  have ha : R.AC (Law.draw U) := fun z hz => (Law.draw_pos ⟨z,he z hz⟩ z).mpr (he z hz)
  rw [Law.KL_eq _ _ ha]
  have hc : R.E (fun z => -log ((Law.draw U).atom z)) = log U.card := by
    conv_rhs => rw [← R.E_const (log U.card)]
    apply R.E_congr_pos
    intro z hz
    rw [Law.draw_weight (he z hz),one_div,log_inv,neg_neg]
  exact congrArg (· - R.H) hc

end ThreeSat.Matching
