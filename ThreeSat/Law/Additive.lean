module
public import ThreeSat.Law.Drift
import all ThreeSat.Law.Drift
public import ThreeSat.Law.BatchCost
import all ThreeSat.Law.BatchCost
@[expose] public section


/-! Composition and product bounds without loss at each level. -/
open Finset Real ThreeSat.Discrete
open scoped Classical
noncomputable section

namespace ThreeSat.Discrete.Law
variable {Ω Γ Y : Type*} (P Q : Law Ω)

theorem drift_bind (K L : Ω → Law Γ) :
    (P.bind K).drift (Q.bind L) ≤ P.drift Q + P.E (fun x => (K x).drift (L x)) := by
  apply drift_le
  intro p q hp hq f
  let s := P.support ∪ Q.support
  have hs : P.support ⊆ s := subset_union_left
  have ht : Q.support ⊆ s := subset_union_right
  let g x := skew (p*P.atom x) (q*Q.atom x)
  have he := P.charges_drift Q p q hp hq g
  rw [P.pay_sum Q hs ht] at he
  rw [mul_add,← add_assoc]
  apply le_trans _ (add_le_add he le_rfl)
  rw [pay,E_bind,E_bind,P.E_eq_on s hs,Q.E_eq_on s ht,P.E_eq_on s hs,
    mul_sum,mul_sum,mul_sum,← sum_add_distrib,← sum_sub_distrib]
  refine sum_le_sum fun x _ => ?_
  have h₁ := mul_nonneg hp (P.atom_nn x)
  have h₂ := mul_nonneg hq (Q.atom_nn x)
  unfold g; rw [pay_eq h₁ h₂]
  simpa only [pay,mul_assoc] using (K x).charges_drift (L x) _ _ h₁ h₂ f

theorem drift_joint (K L : Ω → Law Γ) :
    (P.joint K).drift (Q.joint L) ≤ P.drift Q + P.E (fun x => (K x).drift (L x)) := by
  rw [joint,joint]
  exact (drift_bind _ _ _ _).trans (add_le_add le_rfl (P.E_mono fun _ => drift_map _ _ _))

theorem drift_prod (K L : Law Γ) :
    (P.prod K).drift (Q.prod L) ≤ P.drift Q + K.drift L := by
  simpa only [E_const] using! (P.drift_joint Q (fun _ => K) (fun _ => L))

variable {ι : Type*} [DecidableEq ι] [Inhabited Ω]

theorem drift_batch (s : Finset ι) (K L : ι → Law Ω) :
    (batch s K).drift (batch s L) ≤ ∑ i ∈ s, (K i).drift (L i) := by
  induction s using Finset.induction_on with
  | empty =>
    rw [batch_congr (s := ∅) (P := K) (Q := L) (by simp),drift_self,sum_empty]
  | @insert i s hi ih =>
    rw [← batch_remove K (mem_insert_self i s),← batch_remove L (mem_insert_self i s),
      erase_insert hi,sum_insert hi,add_comm]
    exact (drift_map _ _ _).trans ((drift_prod _ _ _ _).trans (add_le_add ih le_rfl))

end ThreeSat.Discrete.Law
