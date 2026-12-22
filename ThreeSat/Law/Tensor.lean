module
public import ThreeSat.Law.Uniform
import all ThreeSat.Law.Uniform
@[expose] public section


/-! Independent finite products of finitely supported laws. -/

open Finset
open scoped Classical
noncomputable section

namespace ThreeSat.Discrete.Law

variable {α : Type*}

def weighted (s : Finset α) (w : α → ℝ) (hw : ∀ x, 0 ≤ w x) (h : ∑ x ∈ s, w x = 1) :
    Law α where
  E f := ∑ x ∈ s, w x*f x
  finite := by
    let a : Fin (Fintype.card s) → α := fun i => ((Fintype.equivFin s).symm i).val
    have H (f : α → ℝ) : ∑ i, f (a i) = ∑ x ∈ s, f x := by
      rw [Fintype.sum_equiv (Fintype.equivFin s).symm _ (fun x : s => f x) (fun _ => rfl),
        sum_coe_sort]
    exact ⟨_,_,⟨fun i => w (a i),fun _ => hw _,(H w).trans h⟩,a,
      fun f => (H fun x => w x*f x).symm⟩

variable {ι : Type*} [Fintype ι] {A B : ι → Type*}

def tensor (P : (i : ι) → Law (A i)) : Law ((i : ι) → A i) :=
  weighted (Fintype.piFinset (fun i => (P i).support)) (fun x => ∏ i, (P i).atom (x i))
    (fun _ => prod_nonneg fun _ _ => atom_nn _ _) (by
      rw [← prod_univ_sum (fun i => (P i).support) (fun i => (P i).atom)]
      simp only [total,prod_const_one])

theorem E_tensor (P : (i : ι) → Law (A i)) (f : ((i : ι) → A i) → ℝ) :
    (tensor P).E f =
    ∑ x ∈ Fintype.piFinset (fun i => (P i).support), (∏ i, (P i).atom (x i)) * f x := rfl

theorem tensor_mul (P : (i : ι) → Law (A i)) (f : (i : ι) → A i → ℝ) :
    (tensor P).E (fun x => ∏ i, f i (x i)) = ∏ i, (P i).E (f i) := by
  rw [E_tensor]
  simp_rw [← prod_mul_distrib]
  conv_rhs => arg 2; ext i; rw [E_eq]
  rw [prod_univ_sum]

theorem ind_all (p : ι → Prop) : ind (∀ i, p i) = ∏ i, ind (p i) := by
  by_cases h : ∀ i, p i
  · simp [h]
  rw [ind_false h]
  obtain ⟨i,hi⟩ := not_forall.mp h
  exact (prod_eq_zero (mem_univ i) (ind_false hi)).symm

theorem tensor_atom (P : (i : ι) → Law (A i)) (x : (i : ι) → A i) :
    (tensor P).atom x = ∏ i, (P i).atom (x i) := by
  change (tensor P).E (fun y => ind (y = x)) = _
  erw [← tensor_mul P (fun i y => ind (y = x i))]
  apply E_congr
  intro y
  rw [funext_iff,ind_all]

theorem tensor_map (P : (i : ι) → Law (A i)) (f : (i : ι) → A i → B i) :
    (tensor P).map (fun x i => f i (x i)) = tensor (fun i => (P i).map (f i)) := by
  apply atom_ext
  intro x
  rw [tensor_atom]
  change (tensor P).E (fun y => ind ((fun i => f i (y i)) = x)) = _
  erw [← tensor_mul P (fun i y => ind (f i y = x i))]
  apply E_congr
  intro y
  rw [funext_iff,ind_all]

theorem tensor_support (P : (i : ι) → Law (A i)) :
    (tensor P).support = Fintype.piFinset (fun i => (P i).support) := by
  ext x
  rw [mem,tensor_atom,Fintype.mem_piFinset]
  constructor
  · intro h i
    rw [mem]
    exact (P i).atom_nn _ |>.lt_of_ne fun he =>
      h.ne' (prod_eq_zero (mem_univ i) he.symm)
  · exact fun h => prod_pos fun i _ => (mem _ _).mp (h i)

theorem tensor_draw [DecidableEq ι] [∀ i, Nonempty (A i)] (s : (i : ι) → Finset (A i))
    (hs : ∀ i, (s i).Nonempty) :
    tensor (fun i => draw (s i)) = draw (Fintype.piFinset s) := by
  apply atom_ext
  intro x
  rw [tensor_atom,draw_atom (Fintype.piFinset_nonempty.mpr hs),Fintype.mem_piFinset,
    ind_all,Fintype.card_piFinset,Nat.cast_prod,← prod_div_distrib]
  exact prod_congr rfl fun i _ => draw_atom (hs i) _

end ThreeSat.Discrete.Law
