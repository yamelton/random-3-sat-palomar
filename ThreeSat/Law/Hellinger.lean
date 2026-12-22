module
public import ThreeSat.Law.Sequential
import all ThreeSat.Law.Sequential
@[expose] public section


/-! Marginalization and conditional squared Hellinger distances. -/

open Finset Real
open scoped Classical
noncomputable section

namespace ThreeSat.Discrete

theorem hel_eq {p q : ℝ} (hp : 0 ≤ p) (hq : 0 ≤ q) :
    hel p q = p+q-2*√p*√q := by
  rw [hel]
  linarith only [Real.sq_sqrt hp,Real.sq_sqrt hq]

theorem hel_scale {p a b : ℝ} (hp : 0 ≤ p) :
    hel (p*a) (p*b) = p * hel a b := by
  rw [hel,Real.sqrt_mul hp,Real.sqrt_mul hp,← mul_sub,mul_pow,Real.sq_sqrt hp]
  rfl

theorem hel_affine {a b p q : ℝ} (hp : 0 ≤ p) (hq : 0 ≤ q) (ha : 0 ≤ a) (hb : 0 ≤ b) :
    hel (p*a) (q*b) = p*a+q*b-√p*√q*(a+b)+√p*√q*hel a b := by
  rw [hel_eq (mul_nonneg hp ha) (mul_nonneg hq hb),hel_eq ha hb,sqrt_mul hp,sqrt_mul hq]
  ring

theorem hel_abs {p q : ℝ} (hp : 0 ≤ p) (hq : 0 ≤ q) : hel p q ≤ |p-q| := by
  rw [hel_eq hp hq]
  rcases le_total p q with h|h
  · rw [abs_of_nonpos (sub_nonpos.mpr h)]
    linarith only [mul_le_mul_of_nonneg_left (Real.sqrt_le_sqrt h) (Real.sqrt_nonneg p),
      Real.sq_sqrt hp]
  · rw [abs_of_nonneg (sub_nonneg.mpr h)]
    linarith only [mul_le_mul_of_nonneg_right (Real.sqrt_le_sqrt h) (Real.sqrt_nonneg q),
      Real.sq_sqrt hq]

namespace Law
variable {Ω Γ : Type*} (P Q : Law Ω) (K L : Ω → Law Γ)

theorem hel_range : P.hellinger Q ∈ Set.Icc (0:ℝ) (2*P.tv Q) := by
  rw [hellinger,contrast,P.tv_sum Q (s := P.support ∪ Q.support) subset_union_left subset_union_right]
  exact ⟨sum_nonneg fun _ _ => hel_nn _ _,sum_le_sum fun _ _ => hel_abs (P.atom_nn _) (Q.atom_nn _)⟩

theorem hellinger_le_two : P.hellinger Q ≤ 2 :=
  (P.hel_range Q).2.trans (mul_le_of_le_one_right (by norm_num) (P.tv_range Q).2)

theorem hel_sum {p q : ℝ} (hp : 0 ≤ p) (hq : 0 ≤ q)
    {u : Finset Ω} (hP : P.support ⊆ u) (hQ : Q.support ⊆ u) :
    ∑ y ∈ u, hel (p*P.atom y) (q*Q.atom y) = hel p q + √p*√q*P.hellinger Q := by
  simp_rw [fun y => hel_affine hp hq (P.atom_nn y) (Q.atom_nn y)]
  rw [sum_add_distrib,sum_sub_distrib,sum_add_distrib,← mul_sum,← mul_sum,← mul_sum,
    ← mul_sum,sum_add_distrib,P.total_on hP,Q.total_on hQ,hellinger,
    contrast_on _ _ (by simp [hel]) hP hQ,hel_eq hp hq]
  ring

theorem joint_hel {s : Finset Ω} (hp : P.support ⊆ s) (hq : Q.support ⊆ s) :
    (P.joint K).hellinger (Q.joint L) =
      ∑ x ∈ s, (hel (P.atom x) (Q.atom x) + √(P.atom x)*√(Q.atom x)*(K x).hellinger (L x)) := by
  let u := s.biUnion fun x => (K x).support ∪ (L x).support
  have hk (x) (hx : x ∈ s) : (K x).support ⊆ u :=
    fun _ hy => mem_biUnion.mpr ⟨x,hx,mem_union_left _ hy⟩
  have hl (x) (hx : x ∈ s) : (L x).support ⊆ u :=
    fun _ hy => mem_biUnion.mpr ⟨x,hx,mem_union_right _ hy⟩
  rw [hellinger,joint_contrast _ _ _ _ (by simp [hel]) hp hq hk hl]
  exact sum_congr rfl fun x hx => hel_sum _ _ (P.atom_nn _) (Q.atom_nn _) (hk x hx) (hl x hx)

theorem marginal_hel : P.hellinger Q ≤ (P.joint K).hellinger (Q.joint L) := by
  rw [joint_hel _ _ _ _ (s := P.support ∪ Q.support) subset_union_left subset_union_right]
  exact sum_le_sum fun x _ => le_add_of_nonneg_right (mul_nonneg (by positivity) (hel_range _ _).1)

theorem posterior_hel :
    P.E (fun x => (K x).hellinger (L x)) ≤ 4*(P.joint K).hellinger (Q.joint L) := by
  let s := P.support ∪ Q.support
  have hp : P.support ⊆ s := subset_union_left
  have hq : Q.support ⊆ s := subset_union_right
  rw [joint_hel _ _ _ _ hp hq,P.E_eq_on s hp,Finset.mul_sum]
  apply sum_le_sum
  intro x _
  have hx := (K x).hel_range (L x)
  have he : P.atom x ≤ hel (P.atom x) (Q.atom x) + 2*√(P.atom x)*√(Q.atom x) := by
    rw [hel_eq (P.atom_nn _) (Q.atom_nn _)]
    linarith only [Q.atom_nn x]
  have ha := mul_le_mul_of_nonneg_right he hx.1
  have hb := mul_le_mul_of_nonneg_left ((K x).hellinger_le_two (L x))
    (hel_nn (P.atom x) (Q.atom x))
  linarith only [ha,hb,hel_nn (P.atom x) (Q.atom x),
    mul_nonneg (mul_nonneg (Real.sqrt_nonneg (P.atom x)) (Real.sqrt_nonneg (Q.atom x))) hx.1]

end Law
end ThreeSat.Discrete
