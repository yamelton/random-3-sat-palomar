module
public import Direct.PairCost
import all Direct.PairCost
@[expose] public section


/-! Control the site integral by the clause integral, for any trial law. -/
open MeasureTheory Set Filter Finset
open scoped NNReal Classical Topology
noncomputable section

namespace Random3SAT

open ThreeSat.Upper (moments row response signMoment gapMoment)
open OAI.FixedClauseThreshold (limitingCenter)

open Direct

variable {ν : Survey}

theorem site_of_clause (h : Integrable clauseLog
    (Measure.pi (fun _ : Fin 3 => (ν : Measure Message)))) (r : ℝ) :
    Integrable siteLog (sides r ν) ∧ siteCost r ν ≤ (rate r:ℝ)^2 * clauseCost ν := by
  let a := rate r
  let T (p : Message × Factor) := charge (p.1:ℝ) (1-(p.2:ℝ))
  have h₀ := pair_charge (ν:=ν) h
  have h₁ := aggregate (ν:=ν) (μ:=warnings ν) measurable_subtype_coe (fun w => w.2) a h₀.1
  let f (p : Factor × Message) := charge (1-(p.1:ℝ)) (p.2:ℝ)
  have he : f = T ∘ Prod.swap := by
    funext p
    simp [f,T,charge,mul_comm]
  have hi : Integrable f ((signs ν a).prod (warnings ν)) := by
    rw [he]
    exact h₁.1.swap
  have hm : Measurable (fun u : Factor => 1-(u:ℝ)) := by fun_prop
  have h₂ := aggregate (ν:=ν) (μ:=signs ν a) hm
    (fun u => ⟨sub_nonneg.mpr u.2.2,sub_lt_self _ u.2.1⟩) a hi
  have hT : (fun p : Factor × Factor => charge (1-(p.1:ℝ)) (1-(p.2:ℝ))) = -siteLog := by
    funext p
    exact congrArg (fun x => -Real.log x) (gap_eq p)
  dsimp only at h₂
  rw [hT, integrable_neg_iff] at h₂
  refine ⟨h₂.1, ?_⟩
  have ht : siteCost r ν = ∫ p, -siteLog p ∂(signs ν a).prod (signs ν a) :=
    (integral_neg _).symm
  have hh : (∫ p, f p ∂(signs ν a).prod (warnings ν)) ≤
      a * clauseCost ν := by
    rw [he]
    exact (integral_prod_swap T).trans_le
      (h₁.2.trans (mul_le_mul_of_nonneg_left h₀.2 a.coe_nonneg))
  apply ht.trans_le
  exact h₂.2.trans ((mul_le_mul_of_nonneg_left hh a.coe_nonneg).trans_eq
    (by rw [sq, mul_assoc]))

end Random3SAT
