module
public import ThreeSat.Model.Prior
import all ThreeSat.Model.Prior
public import ThreeSat.Matching.Hyper
import all ThreeSat.Matching.Hyper
@[expose] public section


/-! Patterns of matched sockets at a single vertex. -/

open Filter Finset ThreeSat.Discrete Real ThreeSat.Matching ThreeSat.Scale
open scoped Classical Topology
noncomputable section

namespace ThreeSat.Model

namespace Face
variable {P : Palette} (L : Face P)

def all (a : L.A) := range (L.S.width a)
abbrev Pattern (a : L.A) := { j : Finset ℕ // j ∈ (L.all a).powerset }
abbrev Row (a : L.A) := L.Tuple a × L.Pattern a

def full (a : L.A) : L.Pattern a := ⟨L.all a,mem_powerset.mpr (Subset.refl _)⟩
instance (a : L.A) : Nonempty (L.Pattern a) := ⟨L.full a⟩

variable {a : L.A}
theorem allowed (j : L.Pattern a) : j.val ⊆ L.all a := mem_powerset.mp j.property

def removed (w : L.Row a) := hist (L.S.tag w.1) w.2.val
def publicPart (w : L.Pattern a) := hist (L.publicTag a) w.val

theorem row (y : L.Tuple a) : L.S.row y = hist (L.S.tag y) (L.all a) := by
  rw [Side.row,y.property,all]

theorem removed_le (w : L.Row a) : L.removed w ≤ L.S.row w.1 := by
  rw [L.row]; exact hist_mono _ (L.allowed _)

theorem removed_public (w : L.Row a) : collect P.f (L.removed w) = L.publicPart w.2 := by
  rw [removed,collect_hist]
  apply hist_congr
  intro i hi
  have H := mem_range.mp (L.allowed w.2 hi)
  have he := L.visible w.1 i (by rwa [w.1.property])
  rwa [w.1.property] at he

def mask (ε : ℝ) (j : L.Pattern a) := (1-ε)^j.val.card * ε^((L.all a).card - j.val.card)

theorem mask_sum (ε : ℝ) (a : L.A) : ∑ j : L.Pattern a, L.mask ε j = 1 := by
  let f (j : Finset ℕ) := (1-ε)^j.card * ε^((L.all a).card - j.card)
  have he := Finset.sum_subtype (F := inferInstanceAs (Fintype (L.Pattern a))) (p := fun j => j ∈ (L.all a).powerset)
    (L.all a).powerset (fun j => Iff.rfl) f
  change (∑ j : L.Pattern a, f j.val) = 1
  rw [← he]
  have H := prod_add (fun _ => 1-ε) (fun _ => ε) (L.all a)
  simp only [sub_add_cancel,prod_const,one_pow] at H
  refine Eq.trans ?_ H.symm
  apply sum_congr rfl
  intro j hj
  rw [card_sdiff_of_subset (mem_powerset.mp hj)]

theorem mask_pos {ε : ℝ} (he : ε ∈ Set.Ioo (0:ℝ) 1) (j : L.Pattern a) :
    0 < L.mask ε j :=
  mul_pos (pow_pos (sub_pos.mpr he.2) _) (pow_pos he.1 _)

def masks {ε : ℝ} (he : ε ∈ Set.Ioo (0:ℝ) 1) (a : L.A) : Law (L.Pattern a) :=
  Law.weighted univ (L.mask ε) (fun j => (L.mask_pos he j).le) (L.mask_sum ε a)

theorem masks_atom {ε : ℝ} (he : ε ∈ Set.Ioo (0:ℝ) 1) (j : L.Pattern a) :
    (L.masks he a).atom j = L.mask ε j := by
  simp [Law.atom,Law.mass,ind,masks,Law.weighted]

def rows {ε : ℝ} (he : ε ∈ Set.Ioo (0:ℝ) 1) (a : L.A) : Law (L.Row a) :=
  (L.prior a).prod (L.masks he a)

theorem rows_atom {ε : ℝ} (he : ε ∈ Set.Ioo (0:ℝ) 1) (w : L.Row a) :
    (L.rows he a).atom w = L.d w.1 / L.mass a * L.mask ε w.2 := by
  rcases w with ⟨u,j⟩
  rw [rows,Law.prod_atom,weight,masks_atom]

end Face

namespace Template
variable (T : Template)

def openings (x : T.Profile) := T.L.S.pools (T.n x) - T.m x
def holes (x : T.Profile) := ∀ y, T.L.S.row y ≤ T.openings x

variable {T} {ε : ℝ} {α : Type*} {l : Filter α} {A S : α → ℝ} {s : α → T.Profile}

theorem Scales.openings (h : T.Scales ε l A S s) :
    Fast l A S (fun z => T.openings (s z)) (fun i => ε*T.P.e i) := by
  intro i
  have H := (h.pools i).tsub (h.edges i) (h.side.mono fun _ hz => hz i)
  rwa [show T.P.e i - (1-ε)*T.P.e i = ε*T.P.e i by ring] at H

theorem Scales.holes (h : T.Scales ε l A S s) :
    ∀ᶠ z in l, T.holes (s z) :=
  eventually_all.mpr fun y => h.openings.large h.size
    (fun i => mul_pos h.range.1 (T.P.active i).1) (T.L.S.row y)

end Template
end ThreeSat.Model
