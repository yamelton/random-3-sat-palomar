module
public import ThreeSat.Survey.Twins
import all ThreeSat.Survey.Twins
@[expose] public section


/-! A minimal-change transition between arbitrary finitely supported
laws, and its coordinatewise use on a correlated array. -/
open Filter Finset ThreeSat.Discrete Real ThreeSat.Network
open scoped Classical Topology
noncomputable section

namespace ThreeSat.Survey

variable {Ω : Type}

def kept (P Q : Law Ω) (x : Ω) := min (P.atom x) (Q.atom x)
def stay (P Q : Law Ω) (x : Ω) := kept P Q x / P.atom x
def missing (P Q : Law Ω) (x : Ω) := Q.atom x - kept P Q x

theorem kept_le (P Q : Law Ω) (x : Ω) : kept P Q x ≤ P.atom x := min_le_left _ _
theorem kept_nn (P Q : Law Ω) (x : Ω) : 0 ≤ kept P Q x :=
  le_min (P.atom_nn _) (Q.atom_nn _)
theorem stay_ok (P Q : Law Ω) (x : Ω) : Valid (stay P Q x) := by
  refine ⟨div_nonneg (kept_nn _ _ _) (P.atom_nn _),?_⟩
  rcases (P.atom_nn x).eq_or_lt with h|h
  · simp [stay,← h]
  exact (div_le_one h).mpr (kept_le _ _ _)

theorem stay_mul (P Q : Law Ω) (x : Ω) : P.atom x * stay P Q x = kept P Q x := by
  rcases (P.atom_nn x).eq_or_lt with h|h
  · rw [← h,zero_mul]
    exact le_antisymm (kept_nn _ _ _) ((kept_le P Q x).trans h.ge)
  exact mul_div_cancel₀ _ h.ne'

theorem stay_E (P Q : Law Ω) (f : Ω → ℝ) :
    P.E (fun x => stay P Q x * f x) = ∑ x ∈ P.support ∪ Q.support, kept P Q x * f x := by
  rw [P.E_eq_on (P.support ∪ Q.support) subset_union_left]
  simp only [← mul_assoc,stay_mul]

theorem stay_mean (P Q : Law Ω) : P.E (stay P Q) = 1-P.tv Q := by
  simpa only [mul_one,product_overlap] using! stay_E P Q (fun _ => 1)

theorem missing_nn (P Q : Law Ω) (x : Ω) : 0 ≤ missing P Q x :=
  sub_nonneg.mpr (min_le_right _ _)
theorem missing_total (P Q : Law Ω) : ∑ x ∈ P.support ∪ Q.support, missing P Q x = P.tv Q := by
  rw [show (∑ x ∈ P.support ∪ Q.support, missing P Q x) =
    (∑ x ∈ P.support ∪ Q.support, Q.atom x) -
      ∑ x ∈ P.support ∪ Q.support, min (P.atom x) (Q.atom x) from sum_sub_distrib _ _,
    Q.total_on subset_union_right,← product_overlap,sub_sub_cancel]

def residual (P Q : Law Ω) := if h : 0 < P.tv Q then
    Law.weighted (P.support ∪ Q.support) (fun x => missing P Q x / P.tv Q)
      (fun x => div_nonneg (missing_nn _ _ _) h.le)
      (by rw [← sum_div,missing_total,div_self h.ne'])
  else Q

theorem residual_E (P Q : Law Ω) (f : Ω → ℝ) :
    P.tv Q * (residual P Q).E f = ∑ x ∈ P.support ∪ Q.support, missing P Q x * f x := by
  rw [residual]
  split
  · rename_i h
    rw [Law.weighted]
    dsimp only
    rw [mul_sum]
    exact sum_congr rfl fun x _ => by rw [← mul_assoc,mul_div_cancel₀ _ h.ne']
  · rename_i hn
    have hz := le_antisymm (le_of_not_gt hn) (P.tv_range Q).1
    rw [hz,zero_mul]
    have he := (sum_eq_zero_iff_of_nonneg (s := P.support ∪ Q.support)
      (f := missing P Q) fun _ _ => missing_nn _ _ _).mp ((missing_total _ _).trans hz)
    exact (sum_eq_zero fun x hx => by rw [he x hx,zero_mul]).symm

def adjust (P Q : Law Ω) (x : Ω) :=
  (Scale.coin (stay P Q x)).bind fun b => if b then Law.pure x else residual P Q

theorem adjust_E (P Q : Law Ω) (x : Ω) (f : Ω → ℝ) :
    (adjust P Q x).E f = stay P Q x * f x + (1 - stay P Q x) * (residual P Q).E f := by
  simp [adjust,Scale.coin_E (stay_ok P Q x)]

theorem adjust_target (P Q : Law Ω) : P.bind (adjust P Q) = Q := by
  apply Law.ext
  intro f
  simp only [Law.E_bind,adjust_E,Law.E_add,Law.E_mul,Law.E_sub,Law.E_const,stay_mean,
    sub_sub_cancel,residual_E,stay_E]
  rw [Q.E_eq_on (P.support ∪ Q.support) subset_union_right,← sum_add_distrib]
  exact sum_congr rfl fun x _ => by unfold missing; ring

theorem adjust_cost (P Q : Law Ω) :
    P.E (fun x => (Law.pure x).tv (adjust P Q x)) ≤ P.tv Q := by
  have he (x : Ω) : (Law.pure x).tv (adjust P Q x) ≤ 1 - stay P Q x := by
    let f := (Law.pure x).chooseTest (adjust P Q x)
    change f x - (adjust P Q x).E f ≤ _
    rw [adjust_E,← sub_sub,← one_sub_mul]
    exact (sub_le_self _ (mul_nonneg (complement (stay_ok _ _ _)).1
      (Law.E_nonneg _ (fun y => (Law.test_range _ _ y).1)))).trans
        (mul_le_of_le_one_right (complement (stay_ok _ _ _)).1 (Law.test_range _ _ _).2)
  exact (P.E_mono he).trans_eq (by rw [Law.E_sub,Law.E_const,stay_mean,sub_sub_cancel])

theorem adjust_same (P : Law Ω) {x : Ω} (h : 0 < P.atom x) :
    adjust P P x = Law.pure x := by
  have he : stay P P x = 1 := by rw [stay,kept,min_self,div_self h.ne']
  apply Law.ext
  intro f
  simp [adjust_E,he]

end ThreeSat.Survey
