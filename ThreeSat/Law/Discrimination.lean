module
public import ThreeSat.Law.Variation
import all ThreeSat.Law.Variation
@[expose] public section


/-! Triangular discrimination, squared Hellinger distance and Pinsker's inequality. -/

open Finset Set Real
open scoped Classical
noncomputable section

namespace ThreeSat.Discrete

def tri (p q : ℝ) := (p-q)^2/(p+q)
def hel (p q : ℝ) := (√p-√q)^2

theorem tri_nn {p q : ℝ} (hp : 0 ≤ p) (hq : 0 ≤ q) : 0 ≤ tri p q :=
  div_nonneg (sq_nonneg _) (add_nonneg hp hq)
theorem hel_nn (p q : ℝ) : 0 ≤ hel p q := sq_nonneg _

theorem tri_young {p q : ℝ} (hp : 0 ≤ p) (hq : 0 ≤ q) (c : ℝ) :
    2*c*|p-q| ≤ tri p q + c^2*(p+q) := by
  rcases (add_nonneg hp hq).eq_or_lt with h|h
  · have he : p = q := by linarith
    simp [tri,he]
    exact mul_nonneg (sq_nonneg _) (add_nonneg hq hq)
  rw [tri,← sub_le_iff_le_add,le_div_iff₀ h]
  linarith only [sq_nonneg (|p-q|-c*(p+q)),sq_abs (p-q)]

theorem tri_hel {p q : ℝ} (hp : 0 ≤ p) (hq : 0 ≤ q) :
    hel p q ≤ tri p q ∧ tri p q ≤ 2*hel p q := by
  rcases (add_nonneg hp hq).eq_or_lt with h|h
  · have h₀ : p = 0 := by linarith
    have h₁ : q = 0 := by linarith
    simp [tri,hel,h₀,h₁]
  have he : (p-q)^2 = hel p q * (√p+√q)^2 := by
    rw [hel,← mul_pow,mul_comm (√p-√q),← sq_sub_sq,Real.sq_sqrt hp,Real.sq_sqrt hq]
  have ha : p+q ≤ (√p+√q)^2 := by
    nlinarith only [Real.sq_sqrt hp,Real.sq_sqrt hq,Real.sqrt_nonneg p,Real.sqrt_nonneg q]
  have hb : (√p+√q)^2 ≤ 2*(p+q) := by
    linarith only [Real.sq_sqrt hp,Real.sq_sqrt hq,sq_nonneg (√p-√q)]
  rw [tri,he,le_div_iff₀ h,div_le_iff₀ h]
  exact ⟨mul_le_mul_of_nonneg_left ha (hel_nn _ _),
    (mul_le_mul_of_nonneg_left hb (hel_nn _ _)).trans_eq (by ring)⟩

theorem hel_kl {p q : ℝ} (hp : 0 ≤ p) (hq : 0 ≤ q) (h : 0 < p → 0 < q) :
    hel p q ≤ p*log (p/q) + q - p := by
  rcases hp.eq_or_lt with hp|hp
  · simp [← hp,hel,Real.sq_sqrt hq]
  have hq' := h hp
  have hm := Real.sqrt_pos.mpr hp
  have hn := Real.sqrt_pos.mpr hq'
  have he := log_le_sub_one_of_pos (div_pos hn hm)
  rw [Real.log_div hn.ne' hm.ne',log_sqrt hq,log_sqrt hp.le] at he
  have hi := mul_le_mul_of_nonneg_left he hp.le
  rw [mul_sub _ (_/_) 1,mul_one,show p*(√q/√p) = √p*√q by
    rw [mul_div_assoc',div_eq_iff hm.ne']
    linarith only [congrArg (fun x => x*√q) (Real.sq_sqrt hp.le)]] at hi
  rw [hel,Real.log_div hp.ne' hq'.ne']
  linarith only [hi,Real.sq_sqrt hp.le,Real.sq_sqrt hq]

namespace Law
variable {Ω Γ : Type*} (P Q : Law Ω)

def contrast (d : ℝ → ℝ → ℝ) :=
  ∑ x ∈ P.support ∪ Q.support, d (P.atom x) (Q.atom x)
def triangle := P.contrast Q tri
def hellinger := P.contrast Q hel

theorem contrast_on {d : ℝ → ℝ → ℝ} (hd : d 0 0 = 0)
    {s : Finset Ω} (hp : P.support ⊆ s) (hq : Q.support ⊆ s) :
    P.contrast Q d = ∑ x ∈ s, d (P.atom x) (Q.atom x) := by
  apply sum_subset (union_subset hp hq)
  intro x _ h
  have he : ¬0 < P.atom x ∧ ¬0 < Q.atom x := by simpa using h
  rw [le_antisymm (le_of_not_gt he.1) (P.atom_nn _),
    le_antisymm (le_of_not_gt he.2) (Q.atom_nn _),hd]

theorem total_on {s : Finset Ω} (hs : P.support ⊆ s) : ∑ x ∈ s, P.atom x = 1 := by
  simpa only [mul_one,E_const] using (P.E_eq_on s hs (fun _ => 1)).symm

theorem tv_tri : 2*P.tv Q ^ 2 ≤ P.triangle Q := by
  let s := P.support ∪ Q.support
  have h₁ : P.support ⊆ s := subset_union_left
  have h₂ : Q.support ⊆ s := subset_union_right
  have he := sum_le_sum (s := s) fun x _ => tri_young (P.atom_nn x) (Q.atom_nn x) (P.tv Q)
  rw [← mul_sum,← P.tv_sum Q h₁ h₂,sum_add_distrib,← mul_sum,sum_add_distrib,
    P.total_on h₁,Q.total_on h₂] at he
  change _ ≤ ∑ x ∈ s, tri (P.atom x) (Q.atom x)
  linarith only [he]

theorem triangle_compare :
    P.hellinger Q ≤ P.triangle Q ∧ P.triangle Q ≤ 2*P.hellinger Q := by
  unfold triangle hellinger contrast
  rw [mul_sum]
  exact ⟨sum_le_sum fun x _ => (tri_hel (P.atom_nn x) (Q.atom_nn x)).1,
    sum_le_sum fun x _ => (tri_hel (P.atom_nn x) (Q.atom_nn x)).2⟩

theorem hellinger_kl (h : P.AC Q) : P.hellinger Q ≤ P.KL Q := by
  let s := P.support ∪ Q.support
  have h₁ : P.support ⊆ s := subset_union_left
  have h₂ : Q.support ⊆ s := subset_union_right
  have he := sum_le_sum (s := s) fun x _ => hel_kl (P.atom_nn x) (Q.atom_nn x) (h x)
  rw [sum_sub_distrib,sum_add_distrib,P.total_on h₁,Q.total_on h₂,add_sub_cancel_right,
    ← P.E_eq_on s h₁ (fun x => log (P.atom x/Q.atom x))] at he
  exact he

theorem pinsker (h : P.AC Q) : P.tv Q ^ 2 ≤ P.KL Q :=
  le_trans (show P.tv Q ^ 2 ≤ P.hellinger Q by
    linarith only [P.tv_tri Q,(P.triangle_compare Q).2]) (P.hellinger_kl Q h)

end Law
end ThreeSat.Discrete
