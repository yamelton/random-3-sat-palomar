module
public import ThreeSat.Explore.Regular
import all ThreeSat.Explore.Regular
@[expose] public section


/-! A job is a continuation with a prescribed set of outstanding ports.
Convergence is required uniformly over every admissible configuration of
the remaining pools. This lets us concatenate independent branch tests. -/
open Filter Finset ThreeSat.Discrete Real ThreeSat.Matching ThreeSat.Scale ThreeSat.Model
open scoped Classical Topology
noncomputable section

namespace ThreeSat.Explore

variable {P : Palette} {L R : Face P}


structure Job (L R : Face P) where
  A : Type
  left : A → Finset L.Port
  right : A → Finset R.Port
  accepts : A → MarksAt L R → Prop
  test : A → Scene L R → Prop

abbrev Test (L R : Face P) := L.Port → Scene L R → Prop

namespace Job
variable (J : Job L R)

structure Ready (d : Desk L R) (a : J.A) : Prop where
  ok : J.accepts a d.marks
  left : d.l.Available (J.left a)
  right : d.r.Available (J.right a)

def Limit (b : ℝ) :=
  ∀ {α : Type} {l : Filter α} {N : α → ℝ} {d : α → Desk L R}, Regular l N d →
    ∀ a : α → J.A, (∀ᶠ z in l, J.Ready (d z) (a z)) →
    Tendsto (fun z => (d z).sees (J.test (a z))) l (𝓝 b)

def flip : Job R L where
  A := J.A
  left := J.right
  right := J.left
  accepts a x := J.accepts a x.swap
  test a z := J.test a (turn z)

def add (F : Test L R) (i : P.I) : Job L R where
  A := J.A × L.Port
  left z := insert z.2 (J.left z.1)
  right z := J.right z.1
  accepts z x := J.accepts z.1 x ∧ z.2 ∉ J.left z.1 ∧ L.S.colour x.1 z.2 = i
  test z w := J.test z.1 w ∧ F z.2 w

def attach (F : L.V → Scene L R → Prop) (y : L.X) (s : Finset ℕ) : Job L R where
  A := J.A × L.V
  left z := group (L := L) z.2 s ∪ J.left z.1
  right z := J.right z.1
  accepts z x := J.accepts z.1 x ∧ x.1 z.2 = y ∧
    Disjoint (group (L := L) z.2 s) (J.left z.1)
  test z w := J.test z.1 w ∧ F z.2 w

def empty (L R : Face P) : Job L R where
  A := Unit
  left _ := ∅
  right _ := ∅
  accepts _ _ := True
  test _ _ := True

theorem empty_limit (L R : Face P) : (empty L R).Limit 1 := by
  intro α l N d _ _ _
  simpa only [Desk.sees,empty,Law.mass,ind_true True.intro,Law.E_const] using
    (tendsto_const_nhds (f := l) (x := (1:ℝ)))

variable {J} {b : ℝ} {F : Test L R} {i : P.I} {d : Desk L R} {a : J.A} {p : L.Port}

theorem Limit.flip (h : J.Limit b) : J.flip.Limit b := by
  intro α l N d hr a ha
  have he := h hr.flip a (ha.mono fun _ hz => ⟨hz.ok,hz.right,hz.left⟩)
  refine he.congr' ?_
  filter_upwards [hr.ok] with z hz
  rw [Desk.sees,hz.flip_law]
  rfl

theorem Ready.previous (h : (J.add F i).Ready d (a,p)) : J.Ready d a :=
  ⟨h.ok.1,h.left.mono (subset_insert _ _),h.right⟩

theorem Ready.port (h : (J.add F i).Ready d (a,p)) :
    p ∈ d.l.pool ∧ d.l.color p = i :=
  ⟨(h.left _ (mem_insert_self _ _)).1,h.ok.2.2⟩

theorem Ready.before {f : L.V → Scene L R → Prop} {y : L.X} {s : Finset ℕ} {v : L.V}
    (h : (J.attach f y s).Ready d (a,v)) : J.Ready d a :=
  ⟨h.ok.1,h.left.mono subset_union_right,h.right⟩

end Job

def Local (F : Test L R) (p : P.I → ℝ) :=
  ∀ (J : Job L R) (b : ℝ), J.Limit b → ∀ i, (J.add F i).Limit (b*p i)

def Branch (F : Test L R) (p : L.X → ℕ → ℝ) :=
  ∀ (J : Job L R) (b : ℝ), J.Limit b → ∀ y, ∀ j ∈ slots L y,
    (J.attach (fun v => F (v,j)) y ((slots L y).erase j)).Limit (b*p y j)

end ThreeSat.Explore
