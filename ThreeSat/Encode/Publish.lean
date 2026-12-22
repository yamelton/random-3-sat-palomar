module
public import ThreeSat.Encode.Number
import all ThreeSat.Encode.Number
@[expose] public section


/-! Move the partial matching from the canonical ranks to the random
numbering of the vertices and retain the labels on both sides. -/
open Filter Finset ThreeSat.Discrete Real ThreeSat.Matching
open scoped Classical Topology
noncomputable section

namespace ThreeSat.Encode

variable {A B K : Type} [Fintype A] [Fintype B] {D : Plan A B K}
    {n m : ℕ} [NeZero n] [NeZero m] {c : Fin n → A} {d : Fin m → B}
    {u : A → ℕ} {v : B → ℕ}


abbrev Port (A : Type) := (A × ℕ) × ℕ
abbrev Draft (A B : Type) := Edges (Port A) (Port B)

def index (i : ℕ) : Fin 3 := if h : i < 3 then ⟨i,h⟩ else 0

@[simp] theorem index_val (j : Fin 3) : index j.val = j := by simp [index]
theorem val_index {i : ℕ} (h : i < 3) : (index i).val = i := by simp [index,h]

def putL (c : Fin n → A) (p : Port A) : Socket n := (number c p.1,p.2)
def putR (d : Fin m → B) (q : Port B) : Place m := (number d q.1,index q.2)
def publish (c : Fin n → A) (d : Fin m → B) (g : Draft A B) : Page A B n m :=
  ⟨c,d,g.image fun e => (putR d e.2,putL c e.1)⟩

structure Sound (D : Plan A B K) (u : A → ℕ) (v : B → ℕ) (g : Draft A B) : Prop where
  first : Set.InjOn Prod.fst (g : Set (Port A × Port B))
  second : Set.InjOn Prod.snd (g : Set (Port A × Port B))
  lhs : ∀ p q, (p,q) ∈ g → p.1 ∈ bank u ∧ p.2 < D.width p.1.1
  rhs : ∀ p q, (p,q) ∈ g → q.1 ∈ bank v ∧ q.2 < 3
  agree : ∀ p q, (p,q) ∈ g → D.fromVar p.1.1 p.2 = D.fromCl q.1.1 (index q.2)

variable {g g' : Draft A B}
theorem pub_iff {q p} : (q,p) ∈ (publish c d g).order ↔
    ∃ a b, (a,b) ∈ g ∧ putR d b = q ∧ putL c a = p := by
  simp only [publish,mem_image,Prod.mk.injEq,Prod.exists]

theorem putL_inj (hc : hist c univ = u) {p p' : Port A} (h : p.1 ∈ bank u)
    (h' : p'.1 ∈ bank u) (he : putL c p = putL c p') : p = p' :=
  Prod.ext ((numbers hc).inj h h' (congrArg Prod.fst he)) (congrArg (fun z : Socket n => z.2) he)

theorem putR_inj (hd : hist d univ = v) {q q' : Port B}
    (h : q.1 ∈ bank v ∧ q.2 < 3) (h' : q'.1 ∈ bank v ∧ q'.2 < 3)
    (he : putR d q = putR d q') : q = q' :=
  Prod.ext ((numbers hd).inj h.1 h'.1 (congrArg Prod.fst he))
    ((val_index h.2).symm.trans ((congrArg (fun z => z.2.val) he).trans (val_index h'.2)))

namespace Sound
variable (h : Sound D u v g) (hc : hist c univ = u) (hd : hist d univ = v)
include h hc hd

theorem recovers {p q} (hp : p.1 ∈ bank u) (hq : q.1 ∈ bank v ∧ q.2 < 3) :
    (putR d q,putL c p) ∈ (publish c d g).order ↔ (p,q) ∈ g := by
  rw [pub_iff]
  refine ⟨?_,fun e => ⟨_,_,e,rfl,rfl⟩⟩
  rintro ⟨a,b,he,hb,ha⟩
  rwa [← putR_inj hd (h.rhs _ _ he) hq hb,← putL_inj hc (h.lhs _ _ he).1 hp ha]

theorem pub_subset (h' : Sound D u v g') (he : publish c d g = publish c d g') :
    g ⊆ g' := by
  rintro ⟨p,q⟩ hp
  rw [← h'.recovers hc hd (h.lhs _ _ hp).1 (h.rhs _ _ hp),← he]
  exact pub_iff.mpr ⟨_,_,hp,rfl,rfl⟩

theorem links : (publish c d g).order.card = g.card := by
  apply card_image_of_injOn
  rintro ⟨p,q⟩ hp ⟨p',q'⟩ hp' he
  exact Prod.ext (putL_inj hc (h.lhs _ _ hp).1 (h.lhs _ _ hp').1 (congrArg Prod.snd he))
    (putR_inj hd (h.rhs _ _ hp) (h.rhs _ _ hp') (congrArg Prod.fst he))

theorem page : (publish c d g).Fits D := by
  refine ⟨⟨?_,?_,?_⟩,?_⟩
  · rintro ⟨q,p⟩ he
    obtain ⟨a,b,hab,rfl,rfl⟩ := pub_iff.mp he
    refine mem_product.mpr ⟨mem_univ _,mem_bank.mpr ?_⟩
    change a.2 < D.width (c (number c a.1))
    rw [(numbers hc).active a.1 (h.lhs _ _ hab).1]
    exact (h.lhs _ _ hab).2
  · rintro ⟨q,p⟩ he ⟨q',p'⟩ he' heq
    obtain ⟨a,b,hab,rfl,rfl⟩ := pub_iff.mp he
    obtain ⟨a',b',hab',rfl,rfl⟩ := pub_iff.mp he'
    exact congrArg (fun z : Port A × Port B => (putR d z.2,putL c z.1))
      (h.second hab hab' (putR_inj hd (h.rhs _ _ hab) (h.rhs _ _ hab') heq))
  · rintro ⟨q,p⟩ he ⟨q',p'⟩ he' heq
    obtain ⟨a,b,hab,rfl,rfl⟩ := pub_iff.mp he
    obtain ⟨a',b',hab',rfl,rfl⟩ := pub_iff.mp he'
    exact congrArg (fun z : Port A × Port B => (putR d z.2,putL c z.1))
      (h.first hab hab' (putL_inj hc (h.lhs _ _ hab).1 (h.lhs _ _ hab').1 heq))
  · intro q p he
    obtain ⟨a,b,hab,rfl,rfl⟩ := pub_iff.mp he
    change D.fromVar (c (number c a.1)) a.2 = D.fromCl (d (number d b.1)) (index b.2)
    rw [(numbers hc).active _ (h.lhs _ _ hab).1,(numbers hd).active _ (h.rhs _ _ hab).1]
    exact h.agree _ _ hab

end Sound

end ThreeSat.Encode
