module
public import ThreeSat.Law.Drift
import all ThreeSat.Law.Drift
@[expose] public section


/-! Mixtures and the squared Hellinger cost. Constant factors are
kept outside any recursive comparison. -/
open Finset Real ThreeSat.Discrete
open scoped Classical
noncomputable section

namespace ThreeSat.Discrete.Law
variable {Ω Γ Y : Type*} (P Q : Law Ω)

theorem triangle_pay : P.triangle Q = P.pay Q 1 1 (fun x => skew (P.atom x) (Q.atom x)) := by
  rw [P.pay_sum Q (s := P.support ∪ Q.support) subset_union_left subset_union_right]
  simp only [one_mul,pay_eq (P.atom_nn _) (Q.atom_nn _)]
  rfl

theorem pay_le_triangle (f : Ω → ℝ) : P.pay Q 1 1 f ≤ P.triangle Q := by
  rw [P.pay_sum Q (s := P.support ∪ Q.support) subset_union_left subset_union_right]
  simp only [one_mul]
  exact sum_le_sum fun x _ => pay_le (P.atom_nn x) (Q.atom_nn x) _

theorem mix_hel (K L : Ω → Law Γ) :
    (P.bind K).hellinger (P.bind L) ≤ 2 * P.E (fun x => (K x).hellinger (L x)) := by
  refine ((triangle_compare _ _).1.trans_eq (triangle_pay _ _)).trans ?_
  simp only [pay,one_mul,E_bind,← E_sub,← E_scale]
  apply E_mono
  intro x
  have he := fun f => ((K x).pay_le_triangle (L x) f).trans ((K x).triangle_compare (L x)).2
  simp only [pay,one_mul] at he
  exact he _

theorem hel_map (f : Ω → Γ) :
    (P.map f).hellinger (Q.map f) ≤ 2 * P.hellinger Q := by
  refine ((triangle_compare _ _).1.trans_eq (triangle_pay _ _)).trans ?_
  exact (P.pay_le_triangle Q ((fun x => skew ((P.map f).atom x) ((Q.map f).atom x)) ∘ f)).trans
    (P.triangle_compare Q).2

theorem hel_triangle (R : Law Ω) :
    P.hellinger R ≤ 2 * (P.hellinger Q + Q.hellinger R) := by
  let s := P.support ∪ Q.support ∪ R.support
  have hp : P.support ⊆ s := subset_union_left.trans subset_union_left
  have hq : Q.support ⊆ s := subset_union_right.trans subset_union_left
  have hr : R.support ⊆ s := subset_union_right
  have hh {A B : Law Ω} (ha : A.support ⊆ s) (hb : B.support ⊆ s) :
      A.hellinger B = ∑ x ∈ s, hel (A.atom x) (B.atom x) :=
    contrast_on _ _ (by simp [hel]) ha hb
  rw [hh hp hr,hh hp hq,hh hq hr,← sum_add_distrib,mul_sum]
  refine sum_le_sum fun x _ => ?_
  unfold hel
  linarith only [sq_nonneg (√(P.atom x)+√(R.atom x)-2*√(Q.atom x))]

theorem hel_same (K : Ω → Law Γ) :
    (P.joint K).hellinger (Q.joint K) = P.hellinger Q := by
  rw [joint_hel _ _ _ _ (s := P.support ∪ Q.support) subset_union_left subset_union_right]
  have hs (x) : (K x).hellinger (K x) = 0 := by simp [hellinger,contrast,hel]
  simp only [hs,mul_zero,add_zero]
  rfl

end ThreeSat.Discrete.Law
