module
public import ThreeSat.Scale.Public
import all ThreeSat.Scale.Public
public import ThreeSat.Matching.Pinned
import all ThreeSat.Matching.Pinned
@[expose] public section


/-!
Finite type data. Each hidden edge class is a pair consisting of a
public type and a colour. Each hidden vertex class specifies a public
class and all its colours. Zero mass entries are omitted. A common
choice of unit makes all individual masses strictly below one.
-/

open Filter Finset ThreeSat.Discrete Real ThreeSat.Matching ThreeSat.Scale
open scoped Classical Topology
noncomputable section

namespace ThreeSat.Model

structure Palette where
  I : Type
  K : Type
  [finiteI : Fintype I]
  [finiteK : Fintype K]
  [hasI : Nonempty I]
  [hasK : Nonempty K]
  f : I → K
  onto : Function.Surjective f
  e : I → ℝ
  active : ∀ i, e i ∈ Set.Ioo (0:ℝ) 1

attribute [instance] Palette.finiteI Palette.finiteK Palette.hasI Palette.hasK

structure Face (P : Palette) where
  A : Type
  X : Type
  [finiteA : Fintype A]
  [finiteX : Fintype X]
  [hasA : Nonempty A]
  [hasX : Nonempty X]
  S : Side A X P.I
  publicTag : A → ℕ → P.K
  onto : Function.Surjective S.classOf
  visible : ∀ x j, j < S.width (S.classOf x) → P.f (S.tag x j) = publicTag (S.classOf x) j
  d : X → ℝ
  active : ∀ x, d x ∈ Set.Ioo (0:ℝ) 1
  balance : ∀ i, ∑ x, d x * S.row x i = P.e i

attribute [instance] Face.finiteA Face.finiteX Face.hasA Face.hasX

structure Template where
  P : Palette
  L : Face P
  R : Face P
  C : Type
  [finiteC : Fintype C]
  coord : (L.X ⊕ R.X ⊕ P.I) ≃ C

attribute [instance] Template.finiteC

variable {ι κ : Type}

def aggregate [Fintype ι] (f : ι → κ) (d : ι → ℝ) (k : κ) :=
  ∑ x with f x = k, d x

theorem aggregate_pos [Fintype ι] {f : ι → κ} {d : ι → ℝ}
    (hf : Function.Surjective f) (hd : ∀ i, 0 < d i) (k : κ) :
    0 < aggregate f d k := by
  obtain ⟨i,hi⟩ := hf k
  exact sum_pos (fun x _ => hd x) ⟨i,mem_filter.mpr ⟨mem_univ _,hi⟩⟩

namespace Palette

variable (P : Palette)

def mass := aggregate P.f P.e
theorem pos (k : P.K) : 0 < P.mass k := aggregate_pos P.onto (fun i => (P.active i).1) k

abbrev Colour (k : P.K) := {i : P.I // P.f i = k}

instance (k : P.K) : Nonempty (P.Colour k) :=
  let ⟨i,hi⟩ := P.onto k
  ⟨⟨i,hi⟩⟩

end Palette

namespace Face
variable {P : Palette} (L : Face P)

abbrev V := L.A × ℕ
abbrev Port := L.V × ℕ
abbrev Tuple (a : L.A) := {x : L.X // L.S.classOf x = a}

instance (a : L.A) : Nonempty (L.Tuple a) :=
  let ⟨x,hx⟩ := L.onto a
  ⟨⟨x,hx⟩⟩

def mass := aggregate L.S.classOf L.d
theorem pos (a : L.A) : 0 < L.mass a := aggregate_pos L.onto (fun i => (L.active i).1) a

def counts (n : Vec L.X) := collect L.S.classOf n
def vertices (n : Vec L.X) := bank (L.counts n)
def sockets (n : Vec L.X) := L.S.slots Prod.fst (L.vertices n)
def name (p : L.Port) := L.publicTag p.1.1 p.2
def endRank (a : L.A) (n : Vec L.X) : L.V := (a,L.counts n a - 1)
def fresh (a : L.A) (n : Vec L.X) : L.V := (a,L.counts n a)

theorem vertex_counts (n : Vec L.X) :
    hist Prod.fst (L.vertices n) = L.counts n := hist_bank _

theorem not_mem (a : L.A) (n : Vec L.X) : L.fresh a n ∉ L.vertices n := by
  simp [vertices,mem_bank,fresh]

theorem agrees {x : L.V → L.X} {n : Vec L.X}
    (h : Placed Prod.fst L.S.classOf (L.vertices n) n x)
    (p : L.Port) (hp : p ∈ L.sockets n) :
    P.f (L.S.colour x p) = L.name p := by
  obtain ⟨hv,hi⟩ := (L.S.mem_slots Prod.fst).mp hp
  have he := h.allowed _ hv
  rw [Side.colour,L.visible _ _ (by rw [he]; exact hi),he]
  rfl

theorem counts_inc (n : Vec L.X) (y : L.X) :
    L.counts (inc y n) = inc (L.S.classOf y) (L.counts n) := by
  rw [counts,inc,collect_add,collect_unit]
  rfl

theorem end_inc (n : Vec L.X) {a : L.A} {y : L.X} (hy : L.S.classOf y = a) :
    L.endRank a (inc y n) = L.fresh a n := by simp [endRank,fresh,counts_inc,hy]

theorem vertices_inc (n : Vec L.X) {a : L.A} {y : L.X} (hy : L.S.classOf y = a) :
    L.vertices (inc y n) = insert (L.fresh a n) (L.vertices n) := by
  ext p
  simp only [vertices,mem_bank,counts_inc,hy,mem_insert,fresh,Prod.ext_iff]
  by_cases h : a = p.1
  · rw [← h,inc_self]
    simp only [true_and]
    omega
  · simp [inc_diff h,Ne.symm h]

theorem pools_inc (n : Vec L.X) (y : L.X) :
    L.S.pools (inc y n) = L.S.pools n + L.S.row y := by
  rw [inc,Side.pools_add,Side.pools_single]

end Face

namespace Template

variable (T : Template)

def reverse (A B C : Type) : A ⊕ B ⊕ C ≃ B ⊕ A ⊕ C where
  toFun := Sum.elim (Sum.inr ∘ Sum.inl) (Sum.elim Sum.inl (Sum.inr ∘ Sum.inr))
  invFun := Sum.elim (Sum.inr ∘ Sum.inl) (Sum.elim Sum.inl (Sum.inr ∘ Sum.inr))
  left_inv := by rintro (x|x|x) <;> rfl
  right_inv := by rintro (x|x|x) <;> rfl

def flip : Template := ⟨T.P,T.R,T.L,T.C,(reverse _ _ _).trans T.coord⟩
def l (x : T.L.X) : T.C := T.coord (.inl x)
def r (y : T.R.X) : T.C := T.coord (.inr (.inl y))
def e (i : T.P.I) : T.C := T.coord (.inr (.inr i))

abbrev Profile := Vec T.C
def n (x : T.Profile) : Vec T.L.X := x ∘ T.l
def k (x : T.Profile) : Vec T.R.X := x ∘ T.r
def m (x : T.Profile) : Vec T.P.I := x ∘ T.e

theorem coord_cases (c : T.C) :
    (∃ i, c = T.l i) ∨ (∃ j, c = T.r j) ∨ (∃ i, c = T.e i) := by
  obtain ⟨u,rfl⟩ := T.coord.surjective c
  rcases u with (i|j|i)
  · exact .inl ⟨i,rfl⟩
  · exact .inr (.inl ⟨j,rfl⟩)
  · exact .inr (.inr ⟨i,rfl⟩)

def goal (ε : ℝ) (c : T.C) :=
  Sum.elim T.L.d (Sum.elim T.R.d (fun i => (1-ε) * T.P.e i)) (T.coord.symm c)

@[simp] theorem goal_l (ε : ℝ) (x : T.L.X) : T.goal ε (T.l x) = T.L.d x := by simp [l,goal]
@[simp] theorem goal_r (ε : ℝ) (x : T.R.X) : T.goal ε (T.r x) = T.R.d x := by simp [r,goal]
@[simp] theorem goal_e (ε : ℝ) (i : T.P.I) :
    T.goal ε (T.e i) = (1-ε)*T.P.e i := by simp [e,goal]

theorem active {ε : ℝ} (he : ε ∈ Set.Ioo (0:ℝ) 1) (c : T.C) :
    T.goal ε c ∈ Set.Ioo (0:ℝ) 1 := by
  rcases T.coord_cases c with (⟨x,rfl⟩|⟨y,rfl⟩|⟨i,rfl⟩)
  · rw [goal_l]; exact T.L.active _
  · rw [goal_r]; exact T.R.active _
  · rw [goal_e]
    obtain ⟨h,h'⟩ := T.P.active i
    exact ⟨mul_pos (sub_pos.mpr he.2) h,
      (mul_lt_of_lt_one_left h (sub_lt_self _ he.1)).trans h'⟩

theorem goal_flip (ε : ℝ) : T.flip.goal ε = T.goal ε := by
  funext c
  rcases T.coord_cases c with (⟨x,rfl⟩|⟨y,rfl⟩|⟨i,rfl⟩)
  · exact (T.flip.goal_r ε x).trans (T.goal_l ε x).symm
  · exact (T.flip.goal_l ε y).trans (T.goal_r ε y).symm
  · exact (T.flip.goal_e ε i).trans (T.goal_e ε i).symm

end Template
end ThreeSat.Model
