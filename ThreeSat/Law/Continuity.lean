module
public import ThreeSat.Law.Marginal
import all ThreeSat.Law.Marginal
@[expose] public section


/-!
Entropy bounds with no dependence on the number of possible observations.
A clipped conditional log score is bounded and costs at most τ per label.
-/

open Finset Real
open scoped Classical
noncomputable section

namespace ThreeSat.Discrete.Law
variable {Ω Γ Δ : Type*} (P Q : Law Ω) {τ : ℝ}

def score (τ : ℝ) (x : Ω) := -log (max τ (P.atom x))

theorem score_self (τ : ℝ) : P.E (P.score τ) ≤ P.H :=
  P.E_mono_pos fun _ hx => neg_le_neg (log_le_log hx (le_max_right _ _))

theorem score_abs (ht : 0 < τ) (hu : τ ≤ 1) (x : Ω) : |P.score τ x| ≤ -log τ := by
  have he := lt_of_lt_of_le ht (le_max_left τ (P.atom x))
  rw [score,abs_of_nonneg (neg_nonneg.mpr (log_nonpos he.le (max_le hu (P.atom_le x))))]
  exact neg_le_neg (log_le_log ht (le_max_left _ _))

theorem score_bound (ht : 0 < τ) :
    P.H ≤ P.E (Q.score τ) + P.support.card*τ := by
  have he (x : Ω) (hx : x ∈ P.support) :
      P.atom x * -log (P.atom x) - P.atom x * Q.score τ x ≤ Q.atom x - P.atom x + τ := by
    have hp := (P.mem _).mp hx
    have hq := lt_of_lt_of_le ht (le_max_left τ (Q.atom x))
    have hh := log_le_sub_one_of_pos (div_pos hq hp)
    rw [log_div hq.ne' hp.ne'] at hh
    have hi := mul_le_mul_of_nonneg_left hh hp.le
    rw [mul_sub _ (_/_) 1,mul_div_cancel₀ _ hp.ne',mul_one] at hi
    have hv : max τ (Q.atom x) ≤ Q.atom x + τ :=
      max_le (le_add_of_nonneg_left (Q.atom_nn _)) (le_add_of_nonneg_right ht.le)
    unfold score
    linarith only [hi,hv]
  have h := Finset.sum_le_sum he
  rw [sum_sub_distrib,sum_add_distrib,sum_sub_distrib,sum_const,nsmul_eq_mul,P.total] at h
  have ht' : ∑ x ∈ P.support, Q.atom x ≤ 1 := by
    rw [← Q.total_on (s := P.support ∪ Q.support) subset_union_right]
    exact sum_le_sum_of_subset_of_nonneg subset_union_left (fun x _ _ => Q.atom_nn x)
  rw [H,E_eq,E_eq]
  linarith only [h,ht']

theorem H_continuity (ht : 0 < τ) (hu : τ ≤ 1) :
    P.H - Q.H ≤ P.support.card*τ + 2*(-log τ)*P.tv Q := by
  have h := P.bounded_diff Q (neg_nonneg.mpr (log_nonpos ht.le hu)) _ (Q.score_abs ht hu)
  linarith only [P.score_bound Q ht,Q.score_self τ,(abs_le.mp h).2]

theorem fiber_support (f : Ω → Γ) (y : Γ) : (P.fiber f y).support ⊆ P.support := by
  by_cases h : 0 < (P.map f).atom y
  · intro x hx
    rw [mem,fiber_pos _ _ h] at hx
    exact (P.mem _).mpr hx.1
  · unfold fiber given
    rw [dif_neg (show ¬0 < P.mass (fun x => f x = y) from h)]

theorem condH_continuity (ht : 0 < τ) (hu : τ ≤ 1) (f : Ω → Γ) (g : Ω → Δ) :
    P.condH f g - Q.condH f g ≤ (P.map g).support.card*τ + 2*(-log τ)*P.tv Q := by
  let c := fun y => ((Q.fiber f y).map g).score τ
  let a := fun x => c (f x) (g x)
  have he (x) : |a x| ≤ -log τ := score_abs _ ht hu _
  have hp : P.condH f g ≤ P.E a + (P.map g).support.card*τ := by
    have hw := P.cond_E f (fun y x => c y (g x))
    change _ = P.E a at hw
    rw [← hw,← (P.map f).E_const ((P.map g).support.card*τ),← E_add]
    apply E_mono
    intro y
    have h : ((P.fiber f y).map g).support ⊆ (P.map g).support := by
      rw [support_map,support_map]
      intro u hu
      obtain ⟨v,hv,rfl⟩ := mem_image.mp hu
      exact mem_image.mpr ⟨v,P.fiber_support f y hv,rfl⟩
    exact (score_bound _ ((Q.fiber f y).map g) ht).trans (add_le_add_right
      (mul_le_mul_of_nonneg_right (by exact_mod_cast card_le_card h) ht.le) _)
  have hq : Q.E a ≤ Q.condH f g := by
    have hw := Q.cond_E f (fun y x => c y (g x))
    change _ = Q.E a at hw
    rw [← hw]
    exact E_mono _ fun y => score_self ((Q.fiber f y).map g) τ
  have ha := P.bounded_diff Q (neg_nonneg.mpr (log_nonpos ht.le hu)) _ he
  linarith only [hp,hq,(abs_le.mp ha).2]

end ThreeSat.Discrete.Law
