module
public import ThreeSat.Model.Dependence
import all ThreeSat.Model.Dependence
@[expose] public section


/-! Enumerate the partners of a group of new sockets by the socket
indices alone, independently of the rank of the new vertex. -/

open Filter Finset ThreeSat.Discrete Real ThreeSat.Matching ThreeSat.Scale
open scoped Classical Topology
noncomputable section

namespace ThreeSat.Model


variable {A B C I : Type} [Nonempty B] [Fintype I]

def number (v : A) (j : Finset ℕ) : j ≃ (bunch v j) where
  toFun x := ⟨(v,x),mem_image.mpr ⟨x,x.property,rfl⟩⟩
  invFun x := ⟨x.val.2,by
    obtain ⟨i,hi,he⟩ := mem_image.mp x.property
    rw [← he]
    exact hi⟩
  left_inv _ := rfl
  right_inv := by
    rintro ⟨x,hx⟩
    obtain ⟨i,hi,rfl⟩ := mem_image.mp hx
    rfl

theorem prod_bunch (v : A) (j : Finset ℕ) (f : A × ℕ → ℝ) :
    ∏ x ∈ bunch v j, f x = ∏ i ∈ j, f (v,i) :=
  Finset.prod_image (Prod.mk_right_injective v).injOn

theorem group_agree {v : A} {j : Finset ℕ} {a : A × ℕ → I} {b : B → I}
    {p r : Edges (A × ℕ) B} {t : Finset B}
    (hp : p ∈ partners a b (bunch v j) t r)
    {K : Type} (f : ℕ → K) (g : B → K) :
    (∀ e ∈ p, f e.1.2 = g e.2) ↔ (fun i : j => g (mate p (v,i.val))) = (fun i => f i.val) := by
  have H := mem_batch.mp hp
  constructor
  · intro h
    funext i
    have hi : (v,i.val) ∈ left p := by
      rw [H.all_left]
      exact ((number v j) i).property
    exact (h _ (mate_in hi)).symm
  · rintro h ⟨x,y⟩ he
    have hx : x ∈ bunch v j := (mem_product.mp (H.inside he)).1
    obtain ⟨i,hi,rfl⟩ := mem_image.mp hx
    have hm := mate_eq H.toValid he
    have hh := congrFun h ⟨i,hi⟩
    simp only [hm] at hh
    exact hh.symm

theorem group_sample {v : A} {j : Finset ℕ} {a : A × ℕ → I} {b : B → I}
    {r : Edges (A × ℕ) B} {t : Finset B}
    (hs : (partners a b (bunch v j) t r).Nonempty) (u : B → C) :
    ((Law.draw (partners a b (bunch v j) t r)).map
      (fun p (i : j) => u (mate p (v,i.val)))).tv
      (Law.tensor (fun i : j => (Law.draw (cell b (freeR t r) (a (v,i)))).map u)) ≤
      1 - (ways (hist b (freeR t r)) (hist a (bunch v j)):ℝ) /
        (∏ i ∈ j, (hist b (freeR t r) (a (v,i)):ℝ)) := by
  let L := Law.draw (partners a b (bunch v j) t r)
  let Q := fun i => Law.draw (domains a b (bunch v j) t r i)
  let V := L.map (assignment (bunch v j))
  have he : V.tv (Law.tensor Q) ≤ _ := sample_partners hs
  rw [prod_bunch] at he
  have h := (V.tv_map (Law.tensor Q) (fun x i => x (number v j i))).trans he
  rw [Law.tensor_reindex Q] at h
  have H := (Law.tv_map _ _ (fun x i => u (x i))).trans h
  rw [Law.tensor_map] at H
  exact H

end ThreeSat.Model
