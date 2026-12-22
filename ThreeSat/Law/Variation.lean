module
public import ThreeSat.Law.Entropy
import all ThreeSat.Law.Entropy
@[expose] public section


open Finset Set Real
open scoped Classical
noncomputable section

namespace ThreeSat.Discrete.Law
variable {Ω Γ : Type*} (P Q R : Law Ω)

def chooseTest (x : Ω) : ℝ := ind (Q.atom x ≤ P.atom x)
def tv := P.E (P.chooseTest Q) - Q.E (P.chooseTest Q)
theorem test_range (x : Ω) : P.chooseTest Q x ∈ Icc (0:ℝ) 1 :=
  ⟨ind_nonneg _,ind_le _⟩

theorem E_diff {s : Finset Ω} (hp : P.support ⊆ s) (hq : Q.support ⊆ s) (f : Ω → ℝ) :
    P.E f - Q.E f = ∑ x ∈ s, (P.atom x - Q.atom x)*f x := by
  rw [P.E_eq_on s hp,Q.E_eq_on s hq,← Finset.sum_sub_distrib]
  simp only [sub_mul]

theorem test_le (f : Ω → ℝ) (hf : ∀ x, f x ∈ Icc (0:ℝ) 1) :
    P.E f - Q.E f ≤ P.tv Q := by
  have he := P.E_diff Q (s := P.support ∪ Q.support) subset_union_left subset_union_right
  rw [tv,he,he]
  apply sum_le_sum
  intro x _
  by_cases h : Q.atom x ≤ P.atom x
  · rw [chooseTest,ind_true h]
    exact mul_le_mul_of_nonneg_left (hf x).2 (sub_nonneg.mpr h)
  · rw [chooseTest,ind_false h]
    exact mul_le_mul_of_nonpos_left (hf x).1 (sub_nonpos.mpr (le_of_not_ge h))

theorem tv_range : P.tv Q ∈ Icc (0:ℝ) 1 := by
  constructor
  · simpa only [E_const,sub_self] using P.test_le Q (fun _ => 0)
      (fun _ => ⟨le_rfl,zero_le_one⟩)
  · exact (sub_le_self _ (Q.E_nonneg fun x => (P.test_range Q x).1)).trans
      (P.E_le fun x _ => (P.test_range Q x).2)

theorem tv_flip : P.tv Q ≤ Q.tv P := by
  have h := Q.test_le P (fun x => 1-P.chooseTest Q x) (fun x => by
    constructor <;> linarith only [(P.test_range Q x).1,(P.test_range Q x).2])
  rw [E_sub,E_sub,E_const,E_const] at h
  rw [tv]
  linarith only [h]

theorem tv_comm : P.tv Q = Q.tv P := le_antisymm (P.tv_flip Q) (Q.tv_flip P)
@[simp] theorem tv_self : P.tv P = 0 := sub_self _

theorem tv_triangle : P.tv R ≤ P.tv Q + Q.tv R := by
  have ha := P.test_le Q (P.chooseTest R) (P.test_range R)
  have hb := Q.test_le R (P.chooseTest R) (P.test_range R)
  rw [tv]
  linarith only [ha,hb]

theorem test_abs (f : Ω → ℝ) (hf : ∀ x, f x ∈ Icc (0:ℝ) 1) :
    |P.E f - Q.E f| ≤ P.tv Q := by
  apply abs_le.mpr
  refine ⟨?_,P.test_le Q f hf⟩
  rw [P.tv_comm,neg_le]
  simpa only [neg_sub] using Q.test_le P f hf

theorem bounded_diff {c : ℝ} (hc : 0 ≤ c) (f : Ω → ℝ) (hf : ∀ x, |f x| ≤ c) :
    |P.E f - Q.E f| ≤ 2*c*P.tv Q := by
  rcases hc.eq_or_lt with h|h
  · have he : f = fun _ => 0 := funext fun x => abs_nonpos_iff.mp ((hf x).trans h.ge)
    rw [he,E_const,E_const,sub_self,abs_zero,← h,mul_zero,zero_mul]
  have hi := P.test_abs Q (fun x => (f x+c)/(2*c)) (by
    intro x
    have he := abs_le.mp (hf x)
    exact ⟨div_nonneg (by linarith) (by positivity),
      (div_le_one (by positivity)).mpr (by linarith)⟩)
  rw [E_div,E_div,E_add,E_add,E_const,E_const,← sub_div,add_sub_add_right_eq_sub,
    abs_div,abs_of_pos (show 0 < 2*c by positivity),div_le_iff₀ (by positivity),mul_comm] at hi
  exact hi

theorem tv_sum {s : Finset Ω} (hp : P.support ⊆ s) (hq : Q.support ⊆ s) :
    2*P.tv Q = ∑ x ∈ s, |P.atom x - Q.atom x| := by
  have he : ∑ x ∈ s, (P.atom x - Q.atom x) = 0 := by
    simpa only [mul_one,E_const,sub_self] using (P.E_diff Q hp hq (fun _ => 1)).symm
  rw [tv,E_diff _ _ hp hq,Finset.mul_sum]
  conv_rhs => rw [← add_zero (∑ x ∈ s, |P.atom x-Q.atom x|),← he,← sum_add_distrib]
  apply sum_congr rfl
  intro x _
  by_cases h : Q.atom x ≤ P.atom x
  · rw [chooseTest,ind_true h,abs_of_nonneg (sub_nonneg.mpr h)]
    ring
  · rw [chooseTest,ind_false h,abs_of_nonpos (sub_nonpos.mpr (le_of_not_ge h))]
    ring

theorem tv_map (f : Ω → Γ) : (P.map f).tv (Q.map f) ≤ P.tv Q :=
  P.test_le Q (fun x => (P.map f).chooseTest (Q.map f) (f x)) (fun _ => test_range _ _ _)

theorem tv_bind (K : Ω → Law Γ) : (P.bind K).tv (Q.bind K) ≤ P.tv Q := by
  let f := (P.bind K).chooseTest (Q.bind K)
  apply P.test_le Q (fun x => (K x).E f)
  intro x
  exact ⟨(K x).E_nonneg fun y => (test_range _ _ _).1,(K x).E_le fun y _ => (test_range _ _ _).2⟩

theorem tv_kernel (K L : Ω → Law Γ) :
    (P.bind K).tv (P.bind L) ≤ P.E (fun x => (K x).tv (L x)) := by
  rw [tv,E_bind,E_bind,← E_sub]
  exact P.E_mono fun x => (K x).test_le (L x) _ (test_range _ _)

end ThreeSat.Discrete.Law
