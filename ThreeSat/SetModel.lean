module
public import ThreeSat.Unordered
import all ThreeSat.Unordered
@[expose] public section

open OAI.FixedClauseThreshold Filter Set
open scoped Classical Topology
noncomputable section

namespace ThreeSat

namespace Ordering

variable {n m : ℕ}

def successful (n m : ℕ) :
    {s : ClauseSet n m // SetSAT s} × Orders m ≃
      {f : Sample n m // Satisfiable f.val} :=
  let e : {s : ClauseSet n m // SetSAT s} × Orders m ≃
      {p : ClauseSet n m × Orders m // SetSAT p.1} :=
    ⟨fun p => ⟨(p.1.val,p.2),p.1.property⟩,
      fun p => (⟨p.val.1,p.property⟩,p.val.2),fun _ => rfl,fun _ => rfl⟩
  e.trans ((equiv n m).subtypeEquiv (fun ⟨s,e⟩ =>
    (show SetSAT s ↔ Satisfiable (enum (s,e)).val by
      rw [← sat_iff,forget_enum])))

theorem prob : uniformProbability (fun f : Sample n m => Satisfiable f.val) =
    setSATProbability n m := by
  unfold setSATProbability uniformProbability
  rw [← Fintype.card_congr (successful n m), ← Fintype.card_congr (equiv n m),
    Fintype.card_prod,Fintype.card_prod,Nat.cast_mul,Nat.cast_mul,mul_div_mul_right]
  positivity

theorem conditional {α : Type} [Fintype α] [Nonempty α] (p q : α → Prop) :
    uniformProbability (fun x => p x ∧ q x) / uniformProbability q =
      uniformProbability (fun x : {x // q x} => p x.val) := by
  let e : {x : α // p x ∧ q x} ≃ {x : {x // q x} // p x.val} :=
    ⟨fun x => ⟨⟨x.val,x.property.2⟩,x.property.1⟩,
      fun x => ⟨x.val.val,x.property,x.val.property⟩, fun _ => rfl,fun _ => rfl⟩
  unfold uniformProbability
  rw [div_div_div_cancel_right₀ (by positivity : (Fintype.card α:ℝ) ≠ 0)]
  congr 2
  convert Fintype.card_congr e using 2

theorem prob_ext {α : Type} {i j : Fintype α} (p : α → Prop) :
    @uniformProbability α i p = @uniformProbability α j p := by
  rw [Subsingleton.elim i j]

end Ordering

theorem set_eq_distinct {n : ℕ} (hn : 3 ≤ n) (m : ℕ) :
    setSATProbability n m = distinctSATProbability n m := by
  letI : Nonempty (ProperClause n 3) := nonempty_properClause hn
  rw [← Ordering.prob, distinctSATProbability, Ordering.conditional]
  exact Ordering.prob_ext _

def SetThreshold (r : ℝ) : Prop :=
  (∀ c : ℝ, 0 ≤ c → c < r →
    Tendsto (fun n : ℕ => setSATProbability n ⌊c * n⌋₊) atTop (𝓝 1)) ∧
  (∀ c : ℝ, r < c →
    Tendsto (fun n : ℕ => setSATProbability n ⌊c * n⌋₊) atTop (𝓝 0))

theorem IsThreshold.unordered {r : ℝ} (h : IsThreshold r) : SetThreshold r := by
  constructor
  · intro c hc hcr
    apply (h.distinct.1 c hc hcr).congr'
    exact (eventually_ge_atTop (3:ℕ)).mono fun _ hn => (set_eq_distinct hn _).symm
  intro c hcr
  apply (h.distinct.2 c hcr).congr'
  exact (eventually_ge_atTop (3:ℕ)).mono fun _ hn => (set_eq_distinct hn _).symm

end ThreeSat
