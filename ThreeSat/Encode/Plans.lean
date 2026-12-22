module
public import ThreeSat.Encode.Sparse
import all ThreeSat.Encode.Sparse
public import ThreeSat.Matching.Multiplicity
import all ThreeSat.Matching.Multiplicity
@[expose] public section


/-! A labelled partial wiring. The public classes are recovered by
unwinding the branch histories. We express that property as uniqueness
of classes related by the same local tests on every matched slot. -/

open Filter Finset ThreeSat.Discrete Real ThreeSat.Matching
open scoped Classical Topology
noncomputable section

namespace ThreeSat.Encode

variable {A B K : Type} {n m : ℕ}

abbrev Place (m : ℕ) := Fin m × Fin 3
abbrev Socket (n : ℕ) := Fin n × ℕ
abbrev Lit (n : ℕ) := Fin n × Bool
abbrev Text (n m : ℕ) := Place m → Lit n
abbrev Order (n m : ℕ) := Edges (Place m) (Socket n)

structure Plan (A B K : Type) where
  width : A → ℕ
  sign : A → ℕ → Bool
  terminal : A → Prop
  fromVar : A → ℕ → K
  fromCl : B → Fin 3 → K

def Plan.Readable (D : Plan A B K) : Prop :=
  ∀ (R : A → A → Prop) (S : B → B → Prop),
   (∀ a a', R a a' → a = a' ∨ (D.width a = D.width a' ∧
     (D.terminal a ↔ D.terminal a') ∧
     ∀ i, i < D.width a → D.sign a i = D.sign a' i ∧
       ∃ b b' j, S b b' ∧ D.fromVar a i = D.fromCl b j ∧ D.fromVar a' i = D.fromCl b' j)) →
   (∀ b b', S b b' → b = b' ∨
     ∀ j, ∃ a a' i, R a a' ∧ i < D.width a ∧ i < D.width a' ∧
       D.fromVar a i = D.fromCl b j ∧ D.fromVar a' i = D.fromCl b' j) →
   (∀ a a', R a a' → a = a') ∧ (∀ b b', S b b' → b = b')

structure Page (A B : Type) (n m : ℕ) where
  vars : Fin n → A
  clauses : Fin m → B
  order : Order n m

namespace Page

variable (x : Page A B n m) (D : Plan A B K)

def deg := D.width ∘ x.vars
def flags (v : Fin n) : Option Unit :=
  if D.terminal (x.vars v) then some () else none
def missingL := freeR (bank (x.deg D)) x.order
def extraL (v : Fin n) : Option A :=
  if v ∈ (x.missingL D).image Prod.fst then some (x.vars v) else none
def extraR (q : Place m) : Option B :=
  if q ∈ left x.order then none else some (x.clauses q.1)
def extras := (x.flags D,x.extraL D,x.extraR)
def literal (p : Socket n) : Lit n := (p.1,D.sign (x.vars p.1) p.2)
def Extends (f : Text n m) :=
  ∀ q p, (q,p) ∈ x.order → f q = x.literal D p

structure Fits : Prop extends Valid univ (bank (x.deg D)) x.order where
  matchTag : ∀ q p, (q,p) ∈ x.order →
    D.fromVar (x.vars p.1) p.2 = D.fromCl (x.clauses q.1) q.2

theorem flag_positions : marked (x.flags D) = univ.filter (D.terminal ∘ x.vars) := by
  ext i
  erw [marked, mem_filter, mem_filter]
  simp only [flags,mem_univ,true_and,Function.comp_apply]
  split <;> simp_all

theorem extraL_le : (marked (x.extraL D)).card ≤ (x.missingL D).card := by
  refine le_trans (card_le_card ?_) (card_image_le (f := Prod.fst))
  intro i hi
  by_contra hn
  exact (mem_filter.mp hi).2 (if_neg hn)

theorem extraR_pos : marked x.extraR = freeL univ x.order := by
  ext q
  erw [marked, mem_filter,freeL]
  letI : DecidableEq (Place m) := fun a b => Classical.propDecidable (a = b)
  refine Iff.trans ?_ (Finset.mem_sdiff (s := univ) (t := left x.order) (a := q)).symm
  simp only [extraR,mem_univ,true_and]
  by_cases h : q ∈ left x.order <;> simp [h]

variable {x D} {f : Text n m}
theorem Fits.filled (h : x.Fits D) (hf : x.Extends D f) :
    Fills (fun q => (f q).1) Prod.fst (left x.order) (bank (x.deg D))
      (hist (fun q => (f q).1) (left x.order)) x.order := by
  refine ⟨⟨fun e he => mem_product.mpr ⟨in_left he,(mem_product.mp (h.inside he)).2⟩,
    h.first,h.second⟩,fun e he => congrArg Prod.fst (hf _ _ he),?_⟩
  letI : DecidableEq (Place m) := fun x y => Classical.propDecidable (x = y)
  exact (hist_image (fun q => (f q).1) h.first).symm

theorem Fits.histogram (h : x.Fits D) (hf : x.Extends D f) :
    hist Prod.fst (x.missingL D) = x.deg D - hist (fun q => (f q).1) (left x.order) := by
  rw [missingL,(h.filled hf).free_right,hist_bank]

theorem Fits.width (h : x.Fits D) {q p} (he : (q,p) ∈ x.order) :
    p.2 < D.width (x.vars p.1) :=
  mem_bank.mp (mem_product.mp (h.inside he)).2

end Page
end ThreeSat.Encode
