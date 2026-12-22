module
public import Joint.Energy
import all Joint.Energy
public import Consequences.Decay
import all Consequences.Decay
@[expose] public section


/-! Exact counting transfers. The tags used for one independent formula
are m independent permutations of the three slots. The tags used for
a set of clauses are permutations of the clauses themselves. -/
open Filter Finset ThreeSat OAI.FixedClauseThreshold OAI.FixedClauseThreshold.Computability
open scoped Classical Topology
noncomputable section

namespace Random3SAT.Joint

abbrev Orders (k : ℕ) := Equiv.Perm (Fin k)
variable {α : Type} {n m k : ℕ}

def order (s : Finset α) (h : s.card = k) (p : Orders k) : Fin k ≃ ↥s :=
  p.trans (Fintype.equivFinOfCardEq ((Fintype.card_coe _).trans h)).symm

def listing (s : Finset α) (h : s.card = k) (p : Orders k) (i : Fin k) : α :=
  (order s h p i).val

theorem member {s : Finset α} (h : s.card = k) (p : Orders k) (a : α) :
    a ∈ s ↔ ∃ i, listing s h p i = a := by
  constructor
  · intro ha
    obtain ⟨i,hi⟩ := (order s h p).surjective ⟨a,ha⟩
    exact ⟨i,congrArg Subtype.val hi⟩
  rintro ⟨i,rfl⟩
  exact (order s h p i).property

theorem listing_inj {s t : Finset α} {hs : s.card = k} {ht : t.card = k}
    {p q : Orders k} (h : listing s hs p = listing t ht q) : s = t ∧ p = q := by
  have he : s = t := by
    ext x
    rw [member hs p,member ht q,h]
  subst t
  refine ⟨rfl,Equiv.ext fun i => ?_⟩
  have hi : order s hs p i = order s ht q i := Subtype.ext (congrFun h i)
  exact (Fintype.equivFinOfCardEq ((Fintype.card_coe _).trans hs)).symm.injective hi

def listSet (s : Unordered n m) (p : Orders m) : Independent n m :=
  listing s.val s.property p

theorem listSet_inj :
    Function.Injective (fun a : Unordered n m × Orders m => listSet a.1 a.2) := by
  intro a b h
  obtain ⟨he,hp⟩ := listing_inj (show listing a.1.val a.1.property a.2 =
    listing b.1.val b.1.property b.2 from h)
  exact Prod.ext (Subtype.ext he) hp

def clauseOrder (s : VariableSet n 3) (p : Orders 3) : Fin 3 ≃ ↥s.val :=
  order s.val (Finset.mem_powersetCard.mp s.2).2 p

def encode (C : Clause n) (p : Orders 3) : RelaxedClause n :=
  (fun i => (clauseOrder C.1 p i).val, fun i => C.2 (clauseOrder C.1 p i))

theorem encode_inj {C D : Clause n} {p q : Orders 3} (h : encode C p = encode D q) :
    C = D ∧ p = q := by
  rcases C with ⟨s,b⟩
  rcases D with ⟨t,c⟩
  obtain ⟨hs,hp⟩ := listing_inj (show listing s.val (Finset.mem_powersetCard.mp s.2).2 p =
    listing t.val (Finset.mem_powersetCard.mp t.2).2 q from congrArg Prod.fst h)
  have he : s = t := Subtype.ext hs
  subst t
  subst q
  have hb : b = c := by
    funext x
    obtain ⟨i,rfl⟩ := (clauseOrder s p).surjective x
    exact congrFun (congrArg Prod.snd h) i
  subst c
  exact ⟨rfl,rfl⟩

abbrev Tags (m : ℕ) := Fin m → Orders 3

def toRaw (p : Independent n m × Tags m) : Raw n m :=
  fun i => encode (p.1 i) (p.2 i)

theorem toRaw_inj : Function.Injective (@toRaw n m) := by
  intro a b h
  exact Prod.ext (funext fun i => (encode_inj (congrFun h i)).1)
    (funext fun i => (encode_inj (congrFun h i)).2)

theorem list_count (s : Unordered n m) (p : Orders m) (σ : Fin n → Bool) :
    (univ.filter fun i => ¬hit σ (listSet s p i)).card =
    (s.val.filter fun C => ¬hit σ C).card := by
  apply Finset.card_bij (fun i _ => listSet s p i)
  · intro i hi
    exact mem_filter.mpr ⟨(order s.val s.property p i).property,(mem_filter.mp hi).2⟩
  · intro i _ j _ he
    exact (order s.val s.property p).injective (Subtype.ext he)
  · intro C hC
    obtain ⟨hc,hn⟩ := mem_filter.mp hC
    obtain ⟨i,he⟩ := (member s.property p C).mp hc
    change listSet s p i = C at he
    exact ⟨i,mem_filter.mpr ⟨mem_univ _,by rwa [he]⟩,he⟩

theorem list_minimum (s : Unordered n m) (p : Orders m) :
    violations (listSet s p) = setViolations s := by
  unfold violations setViolations
  exact congrArg minimum (funext (list_count s p))

theorem encode_hit (C : Clause n) (p : Orders 3) (σ : Fin n → Bool) :
    relaxedClauseSatisfied σ (encode C p).1 (encode C p).2 ↔ hit σ C := by
  constructor
  · rintro ⟨i,hi⟩
    exact ⟨clauseOrder C.1 p i,hi⟩
  rintro ⟨x,hx⟩
  obtain ⟨i,rfl⟩ := (clauseOrder C.1 p).surjective x
  exact ⟨i,hx⟩

theorem raw_minimum (F : Independent n m) (p : Tags m) :
    clauseMinimum (toRaw (F,p)) = violations F := by
  let V := fun σ => (univ.filter fun i => ¬hit σ (F i)).card
  let I := fun i => (toRaw (F,p) i).1
  let S := fun i => (toRaw (F,p) i).2
  have eq (σ) : relaxedViolations σ I S = V σ := by
    unfold relaxedViolations V
    apply congrArg Finset.card
    ext i
    rw [mem_filter,mem_filter]
    exact and_congr_right (fun _ => not_congr (encode_hit (F i) (p i) σ))
  change relaxedMinimumViolations I S = univ.inf' univ_nonempty V
  apply le_antisymm
  · exact Finset.le_inf' _ _ (fun σ _ => (relaxedMinimum_le I S σ).trans_eq (eq σ))
  obtain ⟨σ,he⟩ := relaxedMinimum_attained I S
  exact (Finset.inf'_le _ (mem_univ σ)).trans_eq ((eq σ).symm.trans he)

end Random3SAT.Joint
