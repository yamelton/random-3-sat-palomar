module
public import ThreeSat.Survey.Scheme
import all ThreeSat.Survey.Scheme
@[expose] public section


/-! Efron--Stein on a socket array. Use the full squared difference
between two independent copies throughout. -/
open Filter Finset ThreeSat.Discrete Real ThreeSat.Network
open scoped Classical Topology
noncomputable section

namespace ThreeSat.Survey

open Function
variable {Ω Γ : Type}

def variance (P : Law Ω) (f : Ω → ℝ) :=
  P.E fun x => P.E fun y => (f x - f y)^2

theorem variance_eq (P : Law Ω) (f : Ω → ℝ) :
    variance P f = 2*(P.E (fun x => f x ^ 2) - (P.E f)^2) := by
  simp only [variance,sub_sq,Law.E_add,Law.E_sub,Law.E_scale,Law.E_mul,Law.E_const]
  ring

theorem variance_map (P : Law Ω) (f : Ω → Γ) (g : Γ → ℝ) :
    variance (P.map f) g = variance P (fun x => g (f x)) := rfl

theorem variance_bind (P : Law Ω) (K : Ω → Law Γ) (f : Γ → ℝ) :
    variance (P.bind K) f = P.E (fun x => variance (K x) f) +
      variance P (fun x => (K x).E f) := by
  simp only [variance_eq,Law.E_bind,Law.E_scale,Law.E_sub]
  ring

theorem variance_pair (P : Law Ω) (Q : Law Γ) (f : Ω × Γ → ℝ) :
    variance (P.prod Q) f ≤ P.E (fun x => variance Q (fun y => f (x,y))) +
      Q.E (fun y => variance P (fun x => f (x,y))) := by
  rw [Law.prod,Law.joint,variance_bind]
  refine add_le_add le_rfl ?_
  unfold variance
  rw [Law.E_comm Q]
  apply Law.E_mono
  intro x
  rw [Law.E_comm Q]
  apply Law.E_mono
  intro u
  simp only [Law.E_map,← Law.E_sub]
  exact Q.E_sq _

theorem overwrite {ι : Type} [DecidableEq ι] (z : ι → Ω) {i j : ι} (h : i ≠ j) (x y : Ω) :
    update (update z i x) j y = update (update z j y) i x := by
  funext k
  by_cases hk : k = i
  · subst k; rw [update_of_ne h,update_self,update_self]
  by_cases hj : k = j
  · subst k; rw [update_self,update_of_ne hk,update_self]
  rw [update_of_ne hj,update_of_ne hk,update_of_ne hk,update_of_ne hj]

theorem variance_batch [Inhabited Ω] (s : Finset ℕ) (Q : ℕ → Law Ω) (f : Row Ω → ℝ) :
    variance (Law.batch s Q) f ≤ ∑ j ∈ s,
      (Law.batch (s.erase j) Q).E (fun z => variance (Q j) (fun x => f (update z j x))) := by
  induction s using Finset.induction_on generalizing f with
  | empty =>
    have he := (Law.batch_congr (s := ∅) (P := Q) (Q := fun _ => Law.pure default) (by simp))
    rw [he,Law.batch_const]
    simp [variance]
  | @insert i s hi ih =>
    rw [← Law.batch_remove Q (mem_insert_self i s),sum_insert hi,erase_insert hi,variance_map]
    refine (variance_pair _ _ _).trans (add_le_add le_rfl ?_)
    refine le_trans (Law.E_mono _ (fun x => ih (fun z => f (update z i x)))) ?_
    rw [Law.E_sum]
    refine sum_le_sum fun j hj => ?_
    have hn : i ≠ j := by rintro rfl; contradiction
    rw [erase_insert_of_ne hn,Law.E_isolate _ (mem_insert_self i (s.erase j)),
      erase_insert (show i ∉ s.erase j from fun h => hi (mem_of_mem_erase h)),Law.E_comm (Q i)]
    simp only [overwrite _ hn]
    exact le_rfl

theorem variance_estimate (P : Law Ω) (f : Ω → ℝ) :
    P.E (fun x => |f x-P.E f|)^2 ≤ variance P f := by
  refine (P.E_sq _).trans (Law.E_mono _ fun x => ?_)
  rw [sq_abs]
  exact le_trans (le_of_eq (by rw [Law.E_sub,Law.E_const]))
    (P.E_sq (fun y => f x - f y))

end ThreeSat.Survey
