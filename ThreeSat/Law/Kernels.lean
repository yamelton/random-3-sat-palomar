module
public import ThreeSat.Law.Variation
import all ThreeSat.Law.Variation
public import ThreeSat.Law.Lists
import all ThreeSat.Law.Lists
@[expose] public section


/-! Marginalization, coupling, and posterior error. -/

open Finset Set Real
open scoped Classical
noncomputable section

namespace ThreeSat.Discrete.Law
variable {Ω Γ Δ : Type*} (P Q : Law Ω) (K L : Ω → Law Γ)

theorem tv_joint :
    (P.joint K).tv (P.joint L) = P.E (fun x => (K x).tv (L x)) := by
  apply le_antisymm
  · have h := tv_kernel P (fun x => (K x).map (fun y => (x,y)))
      (fun x => (L x).map (fun y => (x,y)))
    exact h.trans (P.E_mono fun x => tv_map _ _ _)
  · let f : Ω × Γ → ℝ := fun z => (K z.1).chooseTest (L z.1) z.2
    have h := (P.joint K).test_le (P.joint L) f (fun _ => test_range _ _ _)
    rw [E_joint,E_joint,← E_sub] at h
    exact h

theorem tv_joint_base :
    (P.joint K).tv (Q.joint K) = P.tv Q := by
  refine le_antisymm (P.tv_bind Q _) ?_
  have h := (P.joint K).tv_map (Q.joint K) Prod.fst
  have he (R : Law Ω) : (R.joint K).map Prod.fst = R := by
    ext f
    simp
  rwa [he,he] at h

theorem tv_both :
    (P.joint K).tv (Q.joint L) ≤ P.tv Q + P.E (fun x => (K x).tv (L x)) := by
  rw [add_comm,← tv_joint]
  exact ((P.joint K).tv_triangle (P.joint L) _).trans_eq
    (congrArg (_ + ·) (P.tv_joint_base Q L))

theorem tv_posterior :
    P.E (fun x => (K x).tv (L x)) ≤ 2*(P.joint K).tv (Q.joint L) := by
  rw [← tv_joint]
  have h := (P.joint K).tv_triangle (Q.joint L) (P.joint L)
  rw [tv_joint_base,Q.tv_comm] at h
  have he (R : Law Ω) (M : Ω → Law Γ) : (R.joint M).map Prod.fst = R := by
    ext f
    simp
  have hm := (P.joint K).tv_map (Q.joint L) Prod.fst
  rw [he,he] at hm
  linarith only [hm,h]

theorem tv_conditional (f : Ω → Γ) (g : Ω → Δ) :
    (P.map f).E (fun y => ((P.fiber f y).map g).tv ((Q.fiber f y).map g)) ≤
      2*(P.map fun x => (f x,g x)).tv (Q.map fun x => (f x,g x)) := by
  have he (R : Law Ω) :
      (R.map f).joint (fun y => (R.fiber f y).map g) = R.map fun x => (f x,g x) := by
    apply atom_ext
    rintro ⟨y,z⟩
    rw [joint_atom,fiber_map]
  rw [← he P,← he Q]
  exact tv_posterior _ _ _ _

theorem tv_couple (f g : Ω → Γ) :
    (P.map f).tv (P.map g) ≤ P.mass (fun x => f x ≠ g x) := by
  let h := (P.map f).chooseTest (P.map g)
  change P.E (fun x => h (f x)) - P.E (fun x => h (g x)) ≤ _
  rw [← E_sub]
  apply E_mono
  intro x
  by_cases hx : f x = g x
  · rw [hx,sub_self]; apply ind_nonneg
  · rw [ind_true hx]
    exact (sub_le_self _ (test_range _ _ _).1).trans (test_range _ _ _).2

theorem tv_prod (A B : Law Γ) :
    (P.prod A).tv (Q.prod B) ≤ P.tv Q + A.tv B := by
  simpa only [E_const] using! P.tv_both Q (fun _ => A) (fun _ => B)

theorem tv_sequence {ι : Type*} (A B : ι → Law Γ) (xs : List ι) :
    (sequence A xs).tv (sequence B xs) ≤ (xs.map (fun i => (A i).tv (B i))).sum := by
  induction xs with
  | nil => simp [sequence]
  | cons i xs ih =>
    rw [List.map_cons,List.sum_cons]
    have h := ((A i).prod (sequence A xs)).tv_map ((B i).prod (sequence B xs))
      (fun z => z.1::z.2)
    exact h.trans (((A i).tv_prod (B i) _ _).trans (add_le_add_right ih _))

end ThreeSat.Discrete.Law
