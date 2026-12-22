module
public import ThreeSat.Channel.Bayes
import all ThreeSat.Channel.Bayes
@[expose] public section


/-! Disintegration against a reference law, and additivity over
conditionally independent observations with different alphabets. -/
open Finset Real ThreeSat.Discrete
open scoped Classical
noncomputable section

namespace ThreeSat.Discrete.Law

variable {Y A : Type*} (ν : Law Y) (K : Y → Law A) (Q : Law A)

theorem bind_info (h : ∀ y, 0 < ν.atom y → (K y).AC Q) :
    (ν.bind K).KL Q + (ν.joint K).MI Prod.fst Prod.snd =
      ν.E (fun y => (K y).KL Q) := by
  have hh : (ν.bind K).AC Q := by
    intro x hx
    obtain ⟨y,hy,hx⟩ := (ν.atom_bind_pos K x).mp hx
    exact h y hy x hx
  rw [KL_eq _ _ hh,MI_kernel,sub_add_sub_cancel,E_bind,← E_sub]
  exact ν.E_congr_pos (fun y hy => ((K y).KL_eq Q (h y hy)).symm)

theorem self_info :
    (ν.joint K).MI Prod.fst Prod.snd = ν.E (fun y => (K y).KL (ν.bind K)) := by
  have hh := ν.bind_info K (ν.bind K) fun y hy x hx =>
    (ν.atom_bind_pos _ _).mpr ⟨y,hy,hx⟩
  rw [KL_eq _ _ (fun _ => id),← H,sub_self,zero_add] at hh
  exact hh

theorem ac_of_density {P Q : Law A} {d : A → ℝ}
    (h : ∀ x, P.atom x = Q.atom x * d x) : P.AC Q := by
  intro x hx
  apply (Q.atom_nn x).lt_of_ne
  intro he
  rw [h,← he,zero_mul] at hx
  exact lt_irrefl _ hx

theorem E_of_density {P Q : Law A} {d : A → ℝ}
    (h : ∀ x, P.atom x = Q.atom x * d x) (f : A → ℝ) :
    P.E f = Q.E (fun x => d x * f x) := by
  have hs : P.support ⊆ Q.support := by simpa [Finset.subset_iff] using! ac_of_density h
  rw [E_eq_on P _ hs,Q.E_eq]
  simp only [h,mul_assoc]

variable {J : Type*} [Fintype J] {B : J → Type*} (P R : (j : J) → Law (B j))

theorem E_dep_pick (f : (j : J) → B j → ℝ) (j : J) :
    (tensor P).E (fun q => f j (q j)) = (P j).E (f j) := by
  have H := tensor_mul P (fun i x => if i = j then f i x else 1)
  have he (k : J) : (P k).E (fun x => if k = j then f k x else 1) =
      if k = j then (P k).E (f k) else 1 := by by_cases h : k = j <;> simp [h]
  simpa only [he,Finset.prod_ite_eq',Finset.mem_univ,if_true] using H

theorem tensor_kl (h : ∀ j, (P j).AC (R j)) :
    (tensor P).KL (tensor R) = ∑ j, (P j).KL (R j) := by
  let f := fun j x => log ((P j).atom x / (R j).atom x)
  have hh : (tensor P).E (fun q => ∑ j, f j (q j)) = ∑ j, (P j).KL (R j) := by
    rw [Law.E_sum]
    exact sum_congr rfl fun j _ => E_dep_pick P f j
  refine Eq.trans ?_ hh
  apply E_congr_pos
  intro x hx
  have hm := ((tensor P).mem x).mpr hx
  rw [tensor_support,Fintype.mem_piFinset] at hm
  have hp (j) := ((P j).mem _).mp (hm j)
  rw [tensor_atom,tensor_atom,← prod_div_distrib,Real.log_prod]
  exact fun j _ => div_ne_zero (hp j).ne' (h j _ (hp j)).ne'

end ThreeSat.Discrete.Law
