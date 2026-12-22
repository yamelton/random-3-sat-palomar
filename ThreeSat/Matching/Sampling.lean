module
public import ThreeSat.Matching.Density
import all ThreeSat.Matching.Density
public import ThreeSat.Matching.Limits
import all ThreeSat.Matching.Limits
public import ThreeSat.Law.Tensor
import all ThreeSat.Law.Tensor
@[expose] public section


/-!
Comparison of partner sampling to independent draws from each pool.
The loss in total variation is bounded by the collision probability.
-/

open Finset ThreeSat.Discrete ThreeSat.Cavity
open scoped Classical
noncomputable section

namespace ThreeSat.Matching
variable {α β ι : Type*}

theorem dominated_tv {P Q : Law α} {w : ℝ} (h : ∀ x, 0 < P.atom x → w * P.atom x ≤ Q.atom x) :
    P.tv Q ≤ 1 - w := by
  let f := P.chooseTest Q
  have he : w * P.E f ≤ Q.E f := by
    rw [P.E_eq,Finset.mul_sum,Q.E_eq_on (P.support ∪ Q.support) subset_union_right]
    refine le_trans (b := ∑ x ∈ P.support, Q.atom x * f x) (sum_le_sum ?_) ?_
    · intro x hx
      rw [← mul_assoc]
      exact mul_le_mul_of_nonneg_right (h x ((P.mem _).mp hx)) (P.test_range Q _).1
    · exact sum_le_sum_of_subset_of_nonneg subset_union_left
        (fun x _ _ => mul_nonneg (Q.atom_nn x) (P.test_range Q _).1)
  have hw : w ≤ 1 := by
    have hu := sum_le_sum (s := P.support) fun x hx => h x ((P.mem _).mp hx)
    rw [← Finset.mul_sum,P.total,mul_one] at hu
    apply hu.trans
    have ht := Q.total_on (s := P.support ∪ Q.support) subset_union_right
    exact (sum_le_sum_of_subset_of_nonneg subset_union_left fun x _ _ => Q.atom_nn x).trans_eq ht
  have hf : P.E f ≤ 1 := P.E_le fun _ _ => (P.test_range Q _).2
  change P.E f - Q.E f ≤ _
  nlinarith only [he,mul_nonneg (sub_nonneg.mpr hw) (sub_nonneg.mpr hf)]

theorem sample_tv {X : Finset α} {T : Finset β} [Nonempty α] [Nonempty β] (hX : X.Nonempty)
    (f : α → β) (hf : Set.InjOn f X) (ht : ∀ x ∈ X, f x ∈ T) :
    ((Law.draw X).map f).tv (Law.draw T) ≤ 1 - (X.card : ℝ)/T.card := by
  have he : (Law.draw X).map f = Law.draw (X.image f) := by
    apply Law.ext
    intro k
    rw [Law.E_map,Law.E_draw hX,Law.E_draw (hX.image f),card_image_of_injOn hf,sum_image hf]
  rw [he]
  apply dominated_tv
  intro y hy
  have hy' := (Law.draw_pos (hX.image f) _).mp hy
  rw [Law.draw_weight hy',card_image_of_injOn hf]
  obtain ⟨x,hx,rfl⟩ := mem_image.mp hy'
  rw [Law.draw_weight (ht _ hx)]
  have hp := hX.card_pos
  rw [div_mul_eq_mul_div,mul_one_div,div_self (by positivity)]

variable [Nonempty β] {r p : Edges α β} {x : α} {y : β}
def mate (r : Edges α β) (x : α) : β :=
  if h : x ∈ left r then (left_some.mp h).choose else Classical.arbitrary _

theorem mate_in (h : x ∈ left r) : (x,mate r x) ∈ r := by
  rw [mate,dif_pos h]
  exact (left_some.mp h).choose_spec

theorem mate_eq {s : Finset α} {t : Finset β} (hv : Valid s t r) (he : (x,y) ∈ r) :
    mate r x = y := congrArg Prod.snd (hv.first (mate_in (in_left he)) he rfl)

def assignment (j : Finset α) (p : Edges α β) (x : j) := mate p x.val
def domains (a : α → ι) (b : β → ι) (j : Finset α) (t : Finset β)
    (r : Edges α β) (x : j) := cell b (freeR t r) (a x.val)

variable [Fintype ι] {a : α → ι} {b : β → ι} {j : Finset α} {t : Finset β}
theorem in_domain (hp : p ∈ partners a b j t r) (x : j) :
    assignment j p x ∈ domains a b j t r x := by
  have h := mem_batch.mp hp
  have hx := mate_in (r := p) (x := x.val) (by rw [h.all_left]; exact x.property)
  exact mem_cell.mpr ⟨(mem_product.mp (h.inside hx)).2,(h.agree _ hx).symm⟩

theorem assignment_subset {q : Edges α β} (hp : p ∈ partners a b j t r)
    (hq : q ∈ partners a b j t r) (he : assignment j p = assignment j q) : p ⊆ q := by
  rintro ⟨x,y⟩ hxy
  have hx := (mem_product.mp ((mem_batch.mp hp).inside hxy)).1
  have hm : mate p x = mate q x := congrFun he ⟨x,hx⟩
  have hy := mate_in (r := q) (x := x) (by rw [(mem_batch.mp hq).all_left]; exact hx)
  rwa [← hm,mate_eq (mem_batch.mp hp).toValid hxy] at hy

theorem assign_inj : Set.InjOn (assignment (β := β) j) (partners a b j t r : Set (Edges α β)) := by
  intro p hp q hq he
  change p ∈ partners a b j t r at hp
  change q ∈ partners a b j t r at hq
  exact Finset.Subset.antisymm (assignment_subset hp hq he) (assignment_subset hq hp he.symm)

set_option maxHeartbeats 600000 in
theorem sample_partners (hs : (partners a b j t r).Nonempty) :
    ((Law.draw (partners a b j t r)).map (assignment j)).tv
      (Law.tensor (fun x => Law.draw (domains a b j t r x))) ≤
      1 - (ways (hist b (freeR t r)) (hist a j):ℝ) /
        (∏ x ∈ j, (hist b (freeR t r) (a x):ℝ)) := by
  have hn : ∀ x : j, (domains a b j t r x).Nonempty := by
    obtain ⟨p,hp⟩ := hs
    exact fun x => ⟨_,in_domain hp x⟩
  rw [Law.tensor_draw _ hn]
  have H := sample_tv (T := Fintype.piFinset (domains a b j t r)) hs (assignment j) assign_inj
    (fun p hp => Fintype.mem_piFinset.mpr (in_domain hp))
  rw [Fintype.card_piFinset,partners,full_card] at H
  have hc : ((∏ i : j, (domains a b j t r i).card:ℕ):ℝ) =
      (∏ i ∈ j, (hist b (freeR t r) (a i):ℝ)) :=
    (Nat.cast_prod _ _).trans (prod_coe_sort j (fun i => (hist b (freeR t r) (a i):ℝ)))
  rw [← hc]
  exact H

end ThreeSat.Matching
