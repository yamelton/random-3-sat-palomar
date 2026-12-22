module
public import ThreeSat.Law.Pack
import all ThreeSat.Law.Pack
public import ThreeSat.Law.Kernels
import all ThreeSat.Law.Kernels
@[expose] public section


/-! Reindex, split and compare tuples of independent samples. -/
open Finset Real
open scoped Classical
noncomputable section

namespace ThreeSat.Discrete
namespace Law

variable {ι J K Ω A Γ : Type*}

variable [Fintype J]

theorem tensor_reindex [Fintype ι] (P : ι → Law K) (e : J ≃ ι) :
    (tensor P).map (fun x j => x (e j)) = tensor (P ∘ e) := by
  apply atom_rigid
  intro x h
  obtain ⟨y,_,rfl⟩ := (atom_map_pos _ _ _).mp h
  have he : Function.Injective (fun y : ι → K => fun j => y (e j)) := by
    intro x y he
    exact funext fun i => by simpa using congrFun he (e.symm i)
  rw [atom_inj _ he,tensor_atom,tensor_atom]
  exact (Fintype.prod_equiv e _ _ fun _ => rfl).symm.le

def adjoin (v : J → K) (x : K) : Option J → K := fun i => i.elim x v
def unpair (x : Option J → K) := (fun i => x (some i), x none)
omit [Fintype J] in
theorem adjoin_unpair (x : Option J → K) : adjoin (unpair x).1 (unpair x).2 = x := by
  funext i; cases i <;> rfl
omit [Fintype J] in
@[simp] theorem unpair_adjoin (v : J → K) (x : K) : unpair (adjoin v x) = (v,x) := rfl

theorem tensor_adjoin (P : J → Law K) (Q : Law K) :
    ((tensor P).prod Q).map (fun z => adjoin z.1 z.2) = tensor (adjoin P Q) := by
  apply atom_rigid
  intro x h
  obtain ⟨⟨y,z⟩,_,rfl⟩ := (atom_map_pos _ _ _).mp h
  have he : Function.Injective (fun z : (J → K) × K => adjoin z.1 z.2) :=
    Function.LeftInverse.injective (g := unpair) (fun _ => rfl)
  rw [atom_inj _ he,prod_atom,tensor_atom,tensor_atom,Fintype.prod_option]
  exact (mul_comm _ _).le

theorem E_adjoin (P : J → Law K) (Q : Law K) (f : (Option J → K) → ℝ) :
    (tensor (adjoin P Q)).E f = (tensor P).E fun y => Q.E fun z => f (adjoin y z) := by
  rw [← tensor_adjoin]
  rfl

theorem tensor_pair (P Q : Law K) :
    (P.prod Q).map (fun z (b : Bool) => if b then z.1 else z.2) =
      tensor (fun b : Bool => if b then P else Q) := by
  apply atom_rigid
  intro x h
  obtain ⟨⟨y,z⟩,_,rfl⟩ := (atom_map_pos _ _ _).mp h
  have he : Function.Injective (fun z : K × K => fun b : Bool => if b then z.1 else z.2) :=
    Function.LeftInverse.injective (g := fun a => (a true,a false)) (fun _ => rfl)
  rw [atom_inj _ he,prod_atom,tensor_atom,Fintype.prod_bool]
  simp

theorem dependence_adjoin (P : Law Ω) (X : J → Ω → K) (Y : Ω → K) :
    P.dependence (adjoin X Y) =
      (P.map fun x => (fun j => X j x,Y x)).tv
        ((tensor fun j => P.map (X j)).prod (P.map Y)) := by
  have he : Function.Injective (fun z : (J → K) × K => adjoin z.1 z.2) :=
    Function.LeftInverse.injective (g := unpair) (fun _ => rfl)
  rw [← tv_inj _ _ he,tensor_adjoin,dependence]
  have h (x : Ω) : (fun i => adjoin X Y i x) = adjoin (fun j => X j x) (Y x) := by
    funext i; cases i <;> rfl
  have h' : (fun i => P.map (adjoin X Y i)) = adjoin (fun j => P.map (X j)) (P.map Y) := by
    funext i; cases i <;> rfl
  rw [h',show (fun x i => adjoin X Y i x) = _ from funext h]
  rfl

theorem tv_tensor (P Q : J → Law K) :
    (tensor P).tv (tensor Q) ≤ ∑ j, (P j).tv (Q j) := by
  rw [← tv_inj _ _ pack_inj,pack_tensor,pack_tensor]
  refine (tv_sequence P Q _).trans_eq ?_
  rw [← List.sum_toFinset _ (nodup_toList _),toList_toFinset]


end Law
end ThreeSat.Discrete
