module
public import ThreeSat.Law.Discrimination
import all ThreeSat.Law.Discrimination
public import ThreeSat.Law.Kernels
import all ThreeSat.Law.Kernels
@[expose] public section


/-!
An asymmetric inequality for sequential experiments. Conditional errors
are integrated only under the first process.
-/

open Finset Real
open scoped Classical
noncomputable section

namespace ThreeSat.Discrete

def skew (p q : ℝ) := (p-q)/(p+q)
def cross (p q : ℝ) := 2*p*q/(p+q)

theorem split_skew {p q : ℝ} (h : 0 < p+q) (a b : ℝ) :
    p*a-q*b = skew p q*(p*a+q*b)+cross p q*(a-b) := by
  unfold skew cross
  field_simp
  ring

theorem tri_linear {p q a b : ℝ} (hp : 0 ≤ p) (hq : 0 ≤ q) (ha : 0 ≤ a) (hb : 0 ≤ b) :
    tri (p*a) (q*b) ≤
      skew p q ^ 2 * (p*a+q*b) + 2*skew p q*cross p q*(a-b) + 4*p*tri a b := by
  rcases hp.eq_or_lt with h₀|h₀
  · subst p
    rcases hq.eq_or_lt with he|he
    · simp [tri,skew,cross,← he]
    rcases hb.eq_or_lt with hf|hf
    · simp [tri,cross,← hf]
    unfold tri skew cross
    field_simp
    simp
    exact le_of_eq (by ring)
  rcases hq.eq_or_lt with h₁|h₁
  · subst q
    have hc : 0 ≤ 4*p*tri a b := mul_nonneg (by positivity) (tri_nn ha hb)
    refine le_trans ?_ (le_add_of_nonneg_right hc)
    simp [tri,skew,cross, h₀.ne']
    rcases ha.eq_or_lt with he|he
    · simp [← he]
    field_simp
    exact le_rfl
  rcases (add_nonneg ha hb).eq_or_lt with hh|hh
  · have he : a = 0 := by linarith
    have hf : b = 0 := by linarith
    simp [tri,he,hf]
  have hx : 0 < p*a+q*b := by
    rcases ha.eq_or_lt with he|he
    · have : 0 < b := by linarith
      positivity
    · positivity
  have hd : 0 < p+q := by positivity
  have he : tri (p*a) (q*b) = skew p q ^ 2 * (p*a+q*b) +
      2*skew p q*cross p q*(a-b) + cross p q ^ 2/(p*a+q*b)*(a-b)^2 := by
    rw [tri, split_skew hd]
    field_simp
    ring
  rw [he,add_le_add_iff_left,tri,div_mul_eq_mul_div,← mul_div_assoc,
    div_le_div_iff₀ hx hh,cross]
  have hk : p*q^2*(a+b) ≤ (p+q)^2*(p*a+q*b) := by
    have hw : 0 ≤ p*a*(p^2+2*p*q) + b*(p^2*q+p*q^2+q^3) := by positivity
    linarith only [hw]
  rw [div_pow]
  field_simp
  nlinarith only [mul_le_mul_of_nonneg_right hk (sq_nonneg (a-b))]

namespace Law
variable {Ω Γ : Type*} (P Q : Law Ω) (K L : Ω → Law Γ)

theorem joint_covered {s : Finset Ω} {u : Finset Γ} (hs : P.support ⊆ s)
    (hu : ∀ x ∈ s, (K x).support ⊆ u) : (P.joint K).support ⊆ s ×ˢ u := by
  rintro ⟨x,y⟩ h
  rw [mem,joint_atom] at h
  have hx := hs ((P.mem x).mpr (pos_of_mul_pos_left h ((K x).atom_nn _)))
  exact mem_product.mpr ⟨hx,hu x hx (((K x).mem y).mpr (pos_of_mul_pos_right h (P.atom_nn _)))⟩

theorem joint_contrast {d : ℝ → ℝ → ℝ} (hd : d 0 0 = 0)
    {s : Finset Ω} {u : Finset Γ} (hp : P.support ⊆ s) (hq : Q.support ⊆ s)
    (hk : ∀ x ∈ s, (K x).support ⊆ u) (hl : ∀ x ∈ s, (L x).support ⊆ u) :
    (P.joint K).contrast (Q.joint L) d =
      ∑ x ∈ s, ∑ y ∈ u, d (P.atom x * (K x).atom y) (Q.atom x * (L x).atom y) := by
  rw [contrast_on _ _ hd (joint_covered P K hp hk) (joint_covered Q L hq hl),
    Finset.sum_product]
  simp only [joint_atom]

theorem tri_sum {p q : ℝ} (hp : 0 ≤ p) (hq : 0 ≤ q)
    {u : Finset Ω} (hP : P.support ⊆ u) (hQ : Q.support ⊆ u) :
    ∑ y ∈ u, tri (p*P.atom y) (q*Q.atom y) ≤ tri p q + 4*p*P.triangle Q := by
  have he := sum_le_sum (s := u) fun y _ =>
    tri_linear hp hq (P.atom_nn y) (Q.atom_nn y)
  rw [sum_add_distrib,sum_add_distrib,← mul_sum,← mul_sum,← mul_sum,sum_add_distrib,
    ← mul_sum,← mul_sum,sum_sub_distrib,P.total_on hP,Q.total_on hQ] at he
  rw [triangle,contrast_on _ _ (by simp [tri]) hP hQ]
  have hb : skew p q ^ 2 * (p+q) = tri p q := by
    by_cases hz : p+q = 0
    · simp [tri,hz]
    · unfold skew tri
      field_simp
  simpa only [mul_one,sub_self,mul_zero,add_zero,hb] using he

theorem sequential :
    (P.joint K).triangle (Q.joint L) ≤ P.triangle Q + 4*P.E (fun x => (K x).triangle (L x)) := by
  let s := P.support ∪ Q.support
  let u := s.biUnion fun x => (K x).support ∪ (L x).support
  have hp : P.support ⊆ s := subset_union_left
  have hq : Q.support ⊆ s := subset_union_right
  have hk (x) (hx : x ∈ s) : (K x).support ⊆ u :=
    fun _ hy => mem_biUnion.mpr ⟨x,hx,mem_union_left _ hy⟩
  have hl (x) (hx : x ∈ s) : (L x).support ⊆ u :=
    fun _ hy => mem_biUnion.mpr ⟨x,hx,mem_union_right _ hy⟩
  rw [triangle,joint_contrast _ _ _ _ (by simp [tri]) hp hq hk hl,
    triangle,contrast_on _ _ (by simp [tri]) hp hq,P.E_eq_on s hp,Finset.mul_sum,
    ← sum_add_distrib]
  apply sum_le_sum
  intro x hx
  rw [← mul_assoc 4]
  exact tri_sum _ _ (P.atom_nn x) (Q.atom_nn x) (hk x hx) (hl x hx)

end Law
end ThreeSat.Discrete
