module
public import ThreeSat.Sequences
import all ThreeSat.Sequences
@[expose] public section


/-! A uniformly random set of m different clauses. Each set has
exactly m! orderings, including the empty ordering when m = 0. -/
open OAI.FixedClauseThreshold Filter Set
open scoped Classical Topology
noncomputable section

namespace ThreeSat

abbrev ClauseSet (n m : ℕ) := {s : Finset (ProperClause n 3) // s.card = m}

def SetSAT {n m : ℕ} (s : ClauseSet n m) :=
  ∃ σ : Assignment n, ∀ C ∈ s.val, SatisfiesClause σ C

def setSATProbability (n m : ℕ) :=
  uniformProbability (SetSAT (n:=n) (m:=m))

namespace Ordering

variable {n m : ℕ}

abbrev Sample (n m : ℕ) := {f : OAI.FixedClauseThreshold.Formula n 3 m // Function.Injective f}
abbrev Orders (m : ℕ) := Equiv.Perm (Fin m)

def index (s : ClauseSet n m) : (↥s.val) ≃ Fin m :=
  Fintype.equivFinOfCardEq ((Fintype.card_coe _).trans s.property)

def forget (f : Sample n m) : ClauseSet n m :=
  ⟨Finset.univ.image f.val,
    (Finset.card_image_of_injective _ f.property).trans (by simp)⟩

theorem mem (f : Sample n m) (C : ProperClause n 3) :
    C ∈ (forget f).val ↔ ∃ j, f.val j = C := by
  simp [forget]

def enum (p : ClauseSet n m × Orders m) : Sample n m :=
  ⟨fun i => ((index p.1).symm (p.2 i)).val, fun _ _ h =>
    p.2.injective ((index p.1).symm.injective (Subtype.ext h))⟩

theorem forget_enum (s : ClauseSet n m) (e : Orders m) : forget (enum (s,e)) = s := by
  apply Subtype.ext
  ext C
  rw [mem]
  constructor
  · rintro ⟨i,rfl⟩
    exact ((index s).symm (e i)).property
  intro hc
  refine ⟨e.symm (index s ⟨C,hc⟩),?_⟩
  simp [enum]

theorem inj : Function.Injective (enum (n:=n) (m:=m)) := by
  rintro ⟨s,e⟩ ⟨t,f⟩ he
  have ht := congrArg forget he
  rw [forget_enum,forget_enum] at ht
  subst t
  refine Prod.ext rfl (Equiv.ext fun i => ?_)
  exact (index s).symm.injective (Subtype.ext (congrArg (fun p : Sample n m => p.val i) he))

def perm (f : Sample n m) : Orders m :=
  let j := fun i => index (forget f) ⟨f.val i,(mem f _).mpr ⟨i,rfl⟩⟩
  Equiv.ofBijective j ((Fintype.bijective_iff_injective_and_card j).mpr
    ⟨fun _ _ h => f.property (congrArg Subtype.val ((index (forget f)).injective h)),rfl⟩)

theorem surj : Function.Surjective (enum (n:=n) (m:=m)) := by
  intro f
  refine ⟨(forget f,perm f),Subtype.ext (funext fun i => ?_)⟩
  simp [enum,perm]

def equiv (n m : ℕ) : ClauseSet n m × Orders m ≃ Sample n m :=
  Equiv.ofBijective enum ⟨inj,surj⟩

theorem sat_iff (f : Sample n m) : SetSAT (forget f) ↔ Satisfiable f.val := by
  constructor
  · rintro ⟨σ,h⟩
    exact ⟨σ,fun i => h _ ((mem f _).mpr ⟨i,rfl⟩)⟩
  rintro ⟨σ,h⟩
  refine ⟨σ,fun C hc => ?_⟩
  obtain ⟨i,rfl⟩ := (mem f C).mp hc
  exact h i

end Ordering
end ThreeSat
