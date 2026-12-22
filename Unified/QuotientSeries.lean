module
public import Unified.Quotient
import all Unified.Quotient
@[expose] public section


/-! The series in Section 2 including uniqueness of the coordinate optimizer. -/
noncomputable section
namespace Unified.Quotient

abbrev Seq := ℕ → ℝ
def den (n : ℕ) : ℝ := n + 1
theorem den_pos (n : ℕ) : 0 < den n := by unfold den; positivity

/-- Only moment bounds needed. In particular no Hausdorff condition on the best sequence. -/
structure Regular (w : Seq) : Prop where
  nn : ∀ n, 0 ≤ w n
  bd : ∃ M : ℝ, ∀ n, w n ≤ M
  sm : Summable (fun n => w n / den n)

def Bterm (d : ℕ) (w : Seq) (n : ℕ) := w n ^ gamma d / den n
def B (d : ℕ) (w : Seq) := ∑' n, Bterm d w n
def Cterm (d : ℕ) (x : Seq) (n : ℕ) := x n ^ (d+1) / den n
def C (d : ℕ) (x : Seq) := ∑' n, Cterm d x n
def Jterm (d : ℕ) (r : ℝ) (w x : Seq) (n : ℕ) := cost d r (w n) (x n) / den n
def J (d : ℕ) (r S : ℝ) (w x : Seq) := S + ∑' n, Jterm d r w x n
def G (d : ℕ) (r S : ℝ) (w : Seq) := score d r S (B d w)
def Gamma (d : ℕ) (r S : ℝ) (x : Seq) := S - d * r * C d x
def Dterm (w v x : Seq) (n : ℕ) := x n * (v n - w n) / den n

variable {d : ℕ} {r S : ℝ} {w v x : Seq}

lemma Regular.prod_sm (hw : Regular w) (hx : Regular x) :
    Summable fun n => x n * w n / den n := by
  obtain ⟨M, hM⟩ := hx.bd
  refine Summable.of_nonneg_of_le (fun n =>
    div_nonneg (mul_nonneg (hx.nn n) (hw.nn n)) (den_pos n).le) ?_ (hw.sm.mul_left M)
  intro n
  rw [← mul_div_assoc]
  exact div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_right (hM n) (hw.nn n)) (den_pos n).le

lemma Regular.B_sm (hw : Regular w) (hd : 0 < d) : Summable (Bterm d w) := by
  obtain ⟨M, hM⟩ := hw.bd
  refine Summable.of_nonneg_of_le (fun n =>
    div_nonneg (Real.rpow_nonneg (hw.nn n) _) (den_pos n).le) ?_
    (hw.sm.mul_left (M ^ (d : ℝ)⁻¹))
  intro n
  unfold Bterm
  rw [gamma_eq hd, Real.rpow_add' (hw.nn n) (by positivity), Real.rpow_one, ← mul_div_assoc,
      mul_comm (w n)]
  exact div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_right
    (Real.rpow_le_rpow (hw.nn n) (hM n) (by positivity)) (hw.nn n)) (den_pos n).le

lemma Regular.C_sm (hx : Regular x) (d : ℕ) : Summable (Cterm d x) := by
  obtain ⟨M, hM⟩ := hx.bd
  refine Summable.of_nonneg_of_le (fun n =>
    div_nonneg (pow_nonneg (hx.nn n) _) (den_pos n).le) ?_ (hx.sm.mul_left (M^d))
  intro n
  unfold Cterm
  rw [pow_succ, ← mul_div_assoc]
  exact div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_right
    (pow_le_pow_left₀ (hx.nn n) (hM n) d) (hx.nn n)) (den_pos n).le

lemma Regular.D_sm (hw : Regular w) (hv : Regular v) (hx : Regular x) :
    Summable (Dterm w v x) := by
  unfold Dterm
  simpa only [Dterm, mul_sub, sub_div] using (hv.prod_sm hx).sub (hw.prod_sm hx)

lemma Regular.J_sm (hw : Regular w) (hx : Regular x) (d : ℕ) (r : ℝ) :
    Summable (Jterm d r w x) := by
  unfold Jterm
  simpa only [Jterm, cost, Cterm, sub_div, mul_assoc, mul_div_assoc]
    using ((hx.C_sm d).mul_left r).sub ((hx.prod_sm hw).mul_left 2)

lemma Regular.B_nn (hw : Regular w) (d : ℕ) : 0 ≤ B d w :=
  tsum_nonneg fun n => div_nonneg (Real.rpow_nonneg (hw.nn n) _) (den_pos n).le

lemma best_terms (hd : 0 < d) (hr : 0 < r) (hw : Regular w) :
    Jterm d r w (best d r ∘ w) = fun n => -coeff d r * Bterm d w n := by
  funext n
  simp only [Jterm, Function.comp_apply, cost_best hd hr (hw.nn n), Bterm, mul_div_assoc]

lemma regular_best_series (hd : 0 < d) (hr : 0 < r) (hw : Regular w) :
    Summable (Jterm d r w (best d r ∘ w)) := by
  rw [best_terms hd hr hw]
  exact (hw.B_sm hd).mul_left _

lemma attained (hd : 0 < d) (hr : 0 < r) (hw : Regular w) (S : ℝ) :
    G d r S w = J d r S w (best d r ∘ w) := by
  rw [J, best_terms hd hr hw, tsum_mul_left, neg_mul, ← sub_eq_add_neg]
  rfl

/-- J is minimized over every nonnegative sequence for which the series converges. -/
theorem optimize (hd : 0 < d) (hr : 0 < r) (hw : Regular w)
    (hx : ∀ n, 0 ≤ x n) (hsm : Summable (Jterm d r w x)) (S : ℝ) :
    G d r S w ≤ J d r S w x ∧ (G d r S w = J d r S w x ↔ x = best d r ∘ w) := by
  have ht (n : ℕ) := coordinate hd hr (hw.nn n) (hx n)
  have he (n : ℕ) : Jterm d r w (best d r ∘ w) n ≤ Jterm d r w x n := by
    unfold Jterm
    rw [Function.comp_apply, cost_best hd hr (hw.nn n)]
    exact div_le_div_of_nonneg_right (ht n).1 (den_pos n).le
  have hsm' := regular_best_series hd hr hw
  rw [attained hd hr hw S]
  refine ⟨add_le_add_right (hsm'.tsum_le_tsum he hsm) S, ?_, ?_⟩
  · intro h
    funext n
    apply Classical.byContradiction
    intro hn
    have hl : Jterm d r w (best d r ∘ w) n < Jterm d r w x n := by
      unfold Jterm
      rw [Function.comp_apply, cost_best hd hr (hw.nn n)]
      exact div_lt_div_of_pos_right (lt_of_le_of_ne (ht n).1
        (fun hh => hn ((ht n).2.mp hh))) (den_pos n)
    exact (hsm'.tsum_lt_tsum he hl hsm).ne (add_left_cancel h)
  · rintro rfl
    rfl

end Unified.Quotient
