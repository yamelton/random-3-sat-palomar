module
public import ThreeSat.Cut.Continuity
import all ThreeSat.Cut.Continuity
@[expose] public section


/-! Elementary bounds for probabilities and products of independent tests. -/
open Filter Finset ThreeSat.Discrete Real ThreeSat.Matching ThreeSat.Scale ThreeSat.Model
open scoped Classical Topology
noncomputable section

namespace ThreeSat.Network

abbrev Valid (a : ℝ) := a ∈ Set.Icc (0:ℝ) 1
theorem zero_ok : Valid 0 := ⟨le_rfl,zero_le_one⟩
theorem one_ok : Valid 1 := ⟨zero_le_one,le_rfl⟩
theorem complement {p : ℝ} (hp : Valid p) : Valid (1-p) :=
  ⟨sub_nonneg.mpr hp.2,sub_le_self _ hp.1⟩

theorem ok_prod {ι : Type} {s : Finset ι} {f : ι → ℝ} (hf : ∀ i ∈ s, Valid (f i)) :
    Valid (∏ i ∈ s, f i) :=
  ⟨prod_nonneg fun i hi => (hf i hi).1,
    prod_le_one₀ (fun i hi => (hf i hi).1) (fun i hi => (hf i hi).2)⟩

theorem ok_mean {Ω : Type} (P : Law Ω) {f : Ω → ℝ} (hf : ∀ x, Valid (f x)) :
    Valid (P.E f) :=
  ⟨P.E_nonneg fun x => (hf x).1,P.E_le fun x _ => (hf x).2⟩

theorem ok_dist {p q : ℝ} (hp : Valid p) (hq : Valid q) : Valid |p-q| :=
  ⟨abs_nonneg _,abs_sub_le_iff.mpr ⟨(sub_le_self p hq.1).trans hp.2,
    (sub_le_self q hp.1).trans hq.2⟩⟩

theorem prod_error {ι : Type} {s : Finset ι} {f g : ι → ℝ}
    (hf : ∀ i ∈ s, Valid (f i)) (hg : ∀ i ∈ s, Valid (g i)) :
    |(∏ i ∈ s, f i) - ∏ i ∈ s, g i| ≤ ∑ i ∈ s, |f i-g i| := by
  induction s using Finset.induction_on with
  | empty => simp
  | @insert i s hi ih =>
    have hp := hf i (mem_insert_self _ _)
    have hq := ok_prod (f := g) (fun j (hj : j ∈ s) => hg _ (mem_insert_of_mem hj))
    have hh := ih (fun _ hj => hf _ (mem_insert_of_mem hj)) (fun _ hj => hg _ (mem_insert_of_mem hj))
    rw [prod_insert hi,prod_insert hi,sum_insert hi,add_comm]
    refine le_trans (abs_sub_le _ (f i * ∏ j ∈ s, g j) _) ?_
    rw [← mul_sub,← sub_mul,abs_mul,abs_mul,abs_of_nonneg hp.1,abs_of_nonneg hq.1]
    exact add_le_add ((mul_le_of_le_one_left (abs_nonneg _) hp.2).trans hh)
      (mul_le_of_le_one_right (abs_nonneg _) hq.2)

theorem product_overlap {Ω : Type} (P Q : Law Ω) :
    1 - P.tv Q = ∑ x ∈ P.support ∪ Q.support, min (P.atom x) (Q.atom x) := by
  let s := P.support ∪ Q.support
  have hp : P.support ⊆ s := subset_union_left
  have hq : Q.support ⊆ s := subset_union_right
  have he := sum_congr (s₁ := s) (s₂ := s) rfl
    (f := fun x => 2 * min (P.atom x) (Q.atom x))
    (g := fun x => P.atom x + Q.atom x - |P.atom x - Q.atom x|)
    (fun x _ => by
      dsimp only
      cases le_total (P.atom x) (Q.atom x) with
      | inl h => rw [min_eq_left h,abs_of_nonpos (sub_nonpos.mpr h)]; ring
      | inr h => rw [min_eq_right h,abs_of_nonneg (sub_nonneg.mpr h)]; ring)
  rw [← mul_sum,sum_sub_distrib,sum_add_distrib,← P.tv_sum Q hp hq,P.total_on hp,Q.total_on hq] at he
  change _ = ∑ x ∈ s, _
  linarith only [he]

theorem overlap_product {Ω Γ : Type} (P Q : Law Ω) (R S : Law Γ) :
    (1-P.tv Q)*(1-R.tv S) ≤ 1 - (P.prod R).tv (Q.prod S) := by
  letI : DecidableEq (Ω × Γ) := fun x y => Classical.propDecidable (x = y)
  rw [product_overlap,product_overlap,product_overlap,sum_mul_sum]
  let s := P.support ∪ Q.support
  let t := R.support ∪ S.support
  have hk : (P.prod R).support ∪ (Q.prod S).support ⊆ s ×ˢ t := by
    exact union_subset (Law.joint_covered P _ subset_union_left (fun _ _ => subset_union_left))
      (Law.joint_covered Q _ subset_union_right (fun _ _ => subset_union_right))
  let g (z : Ω × Γ) := min ((P.prod R).atom z) ((Q.prod S).atom z)
  have he : ∑ z ∈ (P.prod R).support ∪ (Q.prod S).support, g z =
      ∑ z ∈ s ×ˢ t, g z :=
    sum_subset hk fun z _ hz => by
      have hh := (not_or.mp (mt mem_union.mpr hz)).1
      unfold g
      rw [le_antisymm (le_of_not_gt (mt (Law.mem _ _).mpr hh))
        (Law.atom_nn _ _),min_eq_left (Law.atom_nn _ _)]
  refine le_trans ?_ he.symm.le
  rw [Finset.sum_product]
  apply sum_le_sum
  intro x _
  refine sum_le_sum fun y _ => ?_
  unfold g
  rw [Law.prod_atom,Law.prod_atom]
  have hb := le_min (R.atom_nn y) (S.atom_nn y)
  exact le_min (mul_le_mul (min_le_left _ _) (min_le_left _ _) hb (P.atom_nn x))
    (mul_le_mul (min_le_right _ _) (min_le_right _ _) hb (Q.atom_nn x))

theorem overlap_batch {Ω : Type} [Inhabited Ω] (s : Finset ℕ) (P Q : ℕ → Law Ω) :
    ∏ j ∈ s, (1-(P j).tv (Q j)) ≤ 1 - (Law.batch s P).tv (Law.batch s Q) := by
  induction s using Finset.induction_on with
  | empty =>
    rw [Law.batch_congr (s := ∅) (P := P) (Q := Q) (by simp)]
    simp
  | @insert i s hi ih =>
    rw [← Law.batch_remove P (mem_insert_self i s),← Law.batch_remove Q (mem_insert_self i s),
      erase_insert hi,prod_insert hi,mul_comm]
    exact le_trans (mul_le_mul_of_nonneg_right ih (complement (Law.tv_range _ _)).1)
      ((overlap_product _ _ _ _).trans (sub_le_sub_left (Law.tv_map _ _ _) _))

end ThreeSat.Network
