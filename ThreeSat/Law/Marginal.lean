module
public import ThreeSat.Law.Hellinger
import all ThreeSat.Law.Hellinger
@[expose] public section


open Finset Real
open scoped Classical
noncomputable section

namespace ThreeSat.Discrete.Law
variable {Ω Γ : Type*} (P Q : Law Ω)

theorem support_map (f : Ω → Γ) : (P.map f).support = P.support.image f := by
  ext y
  simp only [mem,atom_map_pos,mem_image]

theorem atom_onto {f : Ω → Γ} (hf : Function.Injective f) (x : Ω) :
    (P.map f).atom (f x) = P.atom x := by simp only [atom,mass,E_map,hf.eq_iff]

theorem contrast_inj (d : ℝ → ℝ → ℝ) {f : Ω → Γ} (hf : Function.Injective f) :
    (P.map f).contrast (Q.map f) d = P.contrast Q d := by
  rw [contrast,support_map,support_map,← image_union,sum_image hf.injOn]
  simp_rw [fun x => atom_onto P hf x, fun x => atom_onto Q hf x]
  rfl

theorem hellinger_map (f : Ω → Γ) : (P.map f).hellinger (Q.map f) ≤ P.hellinger Q := by
  have he := marginal_hel (P.map f) (Q.map f) (P.fiber f) (Q.fiber f)
  rw [disintegrate,disintegrate] at he
  exact he.trans_eq (contrast_inj P Q hel (fun _ _ h => congrArg Prod.snd h))

theorem hellinger_kernel (K L : Ω → Law Γ) :
    (P.bind K).hellinger (P.bind L) ≤ P.E (fun x => (K x).hellinger (L x)) := by
  have he := (P.joint K).hellinger_map (P.joint L) Prod.snd
  rw [joint_hel _ _ _ _ (s := P.support) (Subset.refl _) (Subset.refl _)] at he
  rw [P.E_eq]
  refine he.trans_eq ?_
  apply sum_congr rfl
  intro x _
  simp [hel,Real.mul_self_sqrt (P.atom_nn x)]

theorem hellinger_equal (K : Ω → Law Γ) :
    (P.joint K).hellinger (Q.joint K) = P.hellinger Q := by
  rw [joint_hel _ _ _ _ (s := P.support ∪ Q.support) subset_union_left subset_union_right]
  have hz (x : Ω) : (K x).hellinger (K x) = 0 := by simp [hellinger,contrast,hel]
  simp only [hz,mul_zero,add_zero]
  rfl

theorem hellinger_conditional (f : Ω → Γ) :
    (P.map f).E (fun y => (P.fiber f y).hellinger (Q.fiber f y)) ≤ 4*P.hellinger Q := by
  have he := posterior_hel (P.map f) (Q.map f) (P.fiber f) (Q.fiber f)
  rw [disintegrate,disintegrate] at he
  exact he.trans (mul_le_mul_of_nonneg_left (hellinger_map P Q _) (by norm_num))

theorem posterior_hel_self (K L : Ω → Law Γ) :
    P.E (fun x => (K x).hellinger (L x)) ≤ (P.joint K).hellinger (P.joint L) := by
  rw [P.E_eq,joint_hel _ _ _ _ (s := P.support) (Subset.refl _) (Subset.refl _)]
  apply sum_le_sum
  intro x _
  simp [hel,Real.mul_self_sqrt (P.atom_nn x)]

theorem hellinger_mixture (K L : Ω → Law Γ) (f : Γ → Ω)
    (hK : ∀ x, 0 < P.atom x → ∀ y, 0 < (K x).atom y → f y = x)
    (hL : ∀ x, 0 < P.atom x → ∀ y, 0 < (L x).atom y → f y = x) :
    (P.bind K).hellinger (P.bind L) = P.E (fun x => (K x).hellinger (L x)) := by
  have hi (M : Ω → Law Γ) (h : ∀ x, 0 < P.atom x → ∀ y, 0 < (M x).atom y → f y = x) :
      (P.bind M).map (fun y => (f y,y)) = P.joint M := by
    ext g
    apply P.E_congr_pos
    intro x hx
    apply (M x).E_congr_pos
    intro y hy
    simp [h x hx y hy]
  have he := ((P.bind K).hellinger_map (P.bind L) (fun y => (f y,y)))
  rw [hi K hK,hi L hL] at he
  exact le_antisymm (P.hellinger_kernel K L)
    ((posterior_hel_self P K L).trans he)

end ThreeSat.Discrete.Law
