module
public import ThreeSat.Law.Tensor
import all ThreeSat.Law.Tensor
public import ThreeSat.Law.Decorrelate
import all ThreeSat.Law.Decorrelate
@[expose] public section


/-! Switch between finite products and lists of independent queries. -/

open Finset Real
open scoped Classical
noncomputable section

namespace ThreeSat.Discrete
namespace Law

variable {ι J K Ω A Γ : Type*}

theorem atom_rigid {P Q : Law Ω} (h : ∀ x, 0 < P.atom x → P.atom x ≤ Q.atom x) :
    P = Q := by
  have he (f : Ω → ℝ) (hf : ∀ x, 0 ≤ f x) : P.E f ≤ Q.E f := by
    let s := P.support ∪ Q.support
    rw [P.E_eq_on s (subset_union_left),Q.E_eq_on s (subset_union_right)]
    exact sum_le_sum fun i _ => mul_le_mul_of_nonneg_right
      (le_of_not_gt fun h' => h'.not_ge (h i ((Q.atom_nn _).trans_lt h'))) (hf i)
  apply atom_ext
  intro x
  have hh := he (fun z => 1-ind (z=x)) (fun _ => sub_nonneg.mpr (ind_le _))
  rw [E_sub,E_sub,E_const,E_const] at hh
  exact le_antisymm (he _ fun _ => ind_nonneg _) (by unfold atom mass; linarith)

theorem atom_inj (P : Law Ω) {f : Ω → Γ} (hf : Function.Injective f) (x : Ω) :
    (P.map f).atom (f x) = P.atom x := by simp [atom,mass,hf.eq_iff]

theorem tv_inj (P Q : Law Ω) {f : Ω → Γ} (hf : Function.Injective f) :
    (P.map f).tv (Q.map f) = P.tv Q := by
  simp only [tv,chooseTest,E_map,atom_inj _ hf]
  rfl

theorem sequence_atom (P : ι → Law K) (s : List ι) (x : ι → K) :
    (sequence P s).atom (s.map x) = (s.map (fun i => (P i).atom (x i))).prod := by
  induction s with
  | nil => simp [sequence,atom,mass]
  | cons i s ih => rw [List.map_cons,List.map_cons,List.prod_cons,seq_atom,ih]

theorem sequence_recode (P : ι → Law K) (s : List J) (a : J → ι) :
    sequence P (s.map a) = sequence (P ∘ a) s := by
  induction s with
  | nil => rfl
  | cons i s ih => rw [List.map_cons,sequence,sequence,ih]; rfl

theorem sequence_const (P : Law K) (s : List ι) :
    sequence (fun _ => P) s = P.draws s.length := by
  induction s with
  | nil => rfl
  | cons i s ih => rw [List.length_cons,sequence,draws,ih]

variable [Fintype J]

def pack (x : J → K) := (univ : Finset J).toList.map x

theorem pack_inj : Function.Injective (pack : (J → K) → List K) := by
  intro x y he
  exact funext fun i => List.map_inj_left.mp he i (by simp)

theorem pack_tensor (P : J → Law K) :
    (tensor P).map pack = sequence P (univ : Finset J).toList := by
  apply atom_rigid
  intro xs h
  obtain ⟨x,_,rfl⟩ := (atom_map_pos _ _ _).mp h
  rw [atom_inj _ pack_inj,tensor_atom,pack,sequence_atom,
    ← List.prod_toFinset _ (nodup_toList _),toList_toFinset]

theorem pack_iid (P : Law K) :
    (tensor (fun _ : J => P)).map pack = P.draws (Fintype.card J) := by
  rw [pack_tensor,sequence_const,length_toList,card_univ]

/-- Joint variation from independence for a finite collection of variables. -/
def dependence (P : Law Ω) (X : J → Ω → K) :=
  (P.map (fun x i => X i x)).tv (tensor (fun i => P.map (X i)))

theorem dependence_project (P : Law Ω) (X : J → Ω → K) (f : J → K → Γ) :
    P.dependence (fun j x => f j (X j x)) ≤ P.dependence X := by
  have h := (P.map (fun x i => X i x)).tv_map (tensor (fun i => P.map (X i)))
    (fun z j => f j (z j))
  rw [tensor_map] at h
  exact h

theorem dependence_pack (P : Law Ω) (X : ι → Ω → K) (s : J → ι) :
    P.dependence (fun j => X (s j)) = Pin.variation P X (pack s) := by
  rw [dependence,← tv_inj _ _ pack_inj,pack_tensor,Pin.variation,Pin.independent,
    pack,sequence_recode]
  unfold Pin.actual Pin.read
  simp only [map_map,Function.comp_def,pack,List.map_map]

theorem E_dependence (P : Law Ω) (X : ι → Ω → K) (R : Law ι) (J : Type*) [Fintype J] :
    (tensor (fun _ : J => R)).E (fun s => P.dependence (fun j => X (s j))) =
    (R.draws (Fintype.card J)).E (Pin.variation P X) := by
  simp_rw [dependence_pack]
  rw [← pack_iid]
  rfl

end Law
end ThreeSat.Discrete
