module
public import ThreeSat.Scale.Balance
import all ThreeSat.Scale.Balance
@[expose] public section


/-! Fourth moments give enough control to discard atypical profiles,
including when a summand costs order N log N. -/

open Finset ThreeSat.Discrete Real
open scoped Classical
noncomputable section

namespace ThreeSat.Scale
variable {ι : Type*} [Fintype ι] {v : ι → ℝ} {N : ℕ}

omit [Fintype ι] in
theorem cubed (v : ι → ℝ) (N : ℕ) (i : ι) (x : Vec ι) (hx : x i ≤ N) :
    part i (fun x => fluct N v i x ^ 3) x ≤ N * (5 * fluct N v i x ^ 2 + 3) := by
  by_cases h : x i = 0
  · rw [part,h,Nat.cast_zero,zero_mul]
    positivity
  have he : fluct N v i (dec i x) = fluct N v i x - 1 := by
    rw [fluct,fluct,dec_self,Nat.cast_sub (Nat.one_le_iff_ne_zero.mpr h)]
    push_cast
    ring
  simp only [part,Δ,he]
  apply mul_le_mul (by exact_mod_cast hx) _ _ (by positivity)
  · nlinarith only [sq_nonneg (fluct N v i x + 1),sq_nonneg (fluct N v i x - 1)]
  · nlinarith only [sq_nonneg (fluct N v i x - 1/2)]

theorem fourth (hv : valid v) (N : ℕ) (i : ι) :
    (profile N v).E (fun x => fluct N v i x ^ 4) ≤ 8*(N:ℝ)^2 := by
  have H := balance hv N i (fun x => fluct N v i x ^ 3)
  simp_rw [← pow_succ'] at H
  rw [H]
  have he := (profile N v).E_mono_pos (fun x hx => cubed v N i x (profile_cap hx i))
  rw [Law.E_scale,Law.E_add,Law.E_scale,Law.E_const] at he
  refine (mul_le_mul_of_nonneg_left he (sub_nonneg.mpr (hv i).2)).trans ?_
  refine (mul_le_of_le_one_left (mul_nonneg (by positivity)
    (add_nonneg (mul_nonneg (by norm_num) ((profile N v).E_nonneg fun _ => sq_nonneg _))
      (by norm_num))) (sub_le_self _ (hv i).1)).trans ?_
  rcases Nat.eq_zero_or_pos N with h|h
  · simp [h]
  · have hn : (1:ℝ) ≤ N := by exact_mod_cast h
    nlinarith only [mul_le_mul_of_nonneg_left (var_le hv N i) (Nat.cast_nonneg (α := ℝ) N),hn]

def Good (N : ℕ) (v : ι → ℝ) (d : ℝ) (x : Vec ι) := ∀ i, |fluct N v i x| ≤ d

theorem bad_fourth (hv : valid v) (N : ℕ) {d : ℝ} (hd : 0 < d) :
    (profile N v).mass (fun x => ¬ Good N v d x) ≤ (Fintype.card ι:ℝ)*8*N^2/d^4 := by
  rw [Law.mass,le_div_iff₀ (by positivity),← Law.E_mul]
  have he (x : Vec ι) : ind (¬ Good N v d x) * d^4 ≤ ∑ i, fluct N v i x ^ 4 := by
    by_cases h : Good N v d x
    · rw [ind_false (not_not.mpr h),zero_mul]
      exact sum_nonneg fun _ _ => by positivity
    rw [ind_true h,one_mul]
    obtain ⟨i,hi⟩ := not_forall.mp h
    have hu := pow_le_pow_left₀ hd.le (le_of_not_ge hi) 4
    rw [Even.pow_abs (by decide : Even 4)] at hu
    exact hu.trans (single_le_sum (f := fun i => fluct N v i x ^ 4)
      (fun _ _ => by positivity) (mem_univ i))
  refine ((profile N v).E_mono he).trans ?_
  rw [Law.E_sum]
  have hi := sum_le_sum (s := univ) (fun i _ => fourth hv N i)
  rw [sum_const,card_univ,nsmul_eq_mul,← mul_assoc] at hi
  exact hi

omit [Fintype ι] in
theorem good_mean (P : Law (Vec ι)) (A : Vec ι → Prop) (f : Vec ι → ℝ) (B C : ℝ)
    (h : ∀ x, 0 < P.atom x → A x → f x ≤ B)
    (hh : ∀ x, 0 < P.atom x → f x ≤ B + C) :
    P.E f ≤ B + C * P.mass (fun x => ¬ A x) := by
  rw [Law.mass,← Law.E_scale,← P.E_const B,← Law.E_add]
  apply P.E_mono_pos
  intro x hx
  by_cases ha : A x
  · simpa [ha] using h x hx ha
  · simpa [ha] using hh x hx

end ThreeSat.Scale
