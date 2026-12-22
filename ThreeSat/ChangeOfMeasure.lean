module
public import OAI.Probability.DilutedSpin.FiniteLaw
import all OAI.Probability.DilutedSpin.FiniteLaw
@[expose] public section


/-!
Finite change of measure for a function with bounded differences.
No inequalities on random formulas are assumed. All expectations here are finite sums.
-/

open OAI.DilutedSpinGlass Finset Real
noncomputable section

namespace ThreeSat
variable {Ω Γ : Type*} [Fintype Ω] [Fintype Γ]

/-- Every atom charged by the first law has positive reference mass. -/
def Dominated (P Q : FiniteLaw Ω) : Prop :=
  ∀ x, 0 < P.weight x → 0 < Q.weight x

def KL (P Q : FiniteLaw Ω) : ℝ :=
  P.expect (fun a => log (P.weight a / Q.weight a))

theorem dominated_uniform [Nonempty Ω] (P : FiniteLaw Ω) :
    Dominated P FiniteLaw.uniform := by
  intro x _
  exact inv_pos.mpr (by exact_mod_cast Fintype.card_pos)

/-- Pointwise form of the entropy variational inequality, also at null atoms. -/
theorem gibbs_atom {p q : ℝ} (hp : 0 ≤ p) (hq : 0 ≤ q) (hs : 0 < p → 0 < q)
    (x : ℝ) : p * (x - log (p / q)) ≤ q * exp x - p := by
  rcases hp.eq_or_lt with he | h
  · subst p
    simpa using mul_nonneg hq (exp_pos x).le
  have hq' := hs h
  have hl := Real.log_le_sub_one_of_pos (div_pos (mul_pos hq' (exp_pos x)) h)
  rw [Real.log_div (by positivity) h.ne', Real.log_mul hq'.ne' (exp_pos _).ne',
    Real.log_exp] at hl
  have h' := mul_le_mul_of_nonneg_right hl h.le
  rw [sub_mul, sub_mul, div_mul_cancel₀ _ h.ne'] at h'
  rw [Real.log_div h.ne' hq'.ne']
  linarith

theorem gibbs (P Q : FiniteLaw Ω) (hd : Dominated P Q) (f : Ω → ℝ) :
    P.expect f - KL P Q ≤ Q.expect (fun x => exp (f x)) - 1 := by
  unfold KL
  rw [← FiniteLaw.expect_sub]
  have h := Finset.sum_le_sum (s := Finset.univ) fun x _ =>
    gibbs_atom (P.nonneg x) (Q.nonneg x) (hd x) (f x)
  rw [Finset.sum_sub_distrib, P.total] at h
  exact h

theorem kl_nonneg {P Q : FiniteLaw Ω} (hd : Dominated P Q) : 0 ≤ KL P Q := by
  have h := gibbs P Q hd (fun _ => 0)
  simpa using h

/-- Dual inequality with an arbitrary upper bound on the log moment. -/
theorem transfer (P Q : FiniteLaw Ω) (hd : Dominated P Q)
    (f : Ω → ℝ) {u : ℝ} (h : Q.expect (fun x => exp (f x)) ≤ exp u) :
    P.expect f ≤ KL P Q + u := by
  have h' := gibbs P Q hd (fun x => f x - u)
  simp only [Real.exp_sub, FiniteLaw.expect_sub, FiniteLaw.expect_const,
    FiniteLaw.expect_div] at h'
  have hu := (div_le_one (exp_pos u)).mpr h
  linarith

/-- Product of independent copies. -/
def iid (P : FiniteLaw Ω) (m : ℕ) : FiniteLaw (Fin m → Ω) :=
  FiniteLaw.pi (fun _ => P)

theorem iid_cons (P : FiniteLaw Ω) {m : ℕ} (f : (Fin (m+1) → Ω) → ℝ) :
    (iid P (m+1)).expect f =
      P.expect (fun x => (iid P m).expect (fun xs => f (Fin.cons x xs))) := by
  exact FiniteLaw.expect_pi_cons (fun _ => P) f

def OneChange {m : ℕ} (f : (Fin m → Ω) → ℝ) : Prop :=
  ∀ (i : Fin m) (x y : Fin m → Ω), (∀ j, j ≠ i → x j = y j) → f x ≤ f y + 1

theorem mean_deviation (P : FiniteLaw Ω) (f : Ω → ℝ) (hf : ∀ a b, f a ≤ f b + 1)
    (x : Ω) : |P.expect f - f x| ≤ 1 := by
  have hi := P.expect_mono (fun y => hf y x)
  have lo := P.expect_mono (fun y => hf x y)
  simp only [FiniteLaw.expect_add, FiniteLaw.expect_const] at hi lo
  exact abs_le.mpr ⟨by linarith, by linarith⟩

theorem one_coordinate_mgf (P : FiniteLaw Ω) (f : Ω → ℝ)
    (hf : ∀ a b, f a ≤ f b + 1) {t : ℝ} (ht : 0 ≤ t) (ht' : t ≤ 1) :
    P.expect (fun x => exp (t * (P.expect f - f x))) ≤ exp (t^2) := by
  calc
    _ ≤ P.expect (fun x => 1 + t * (P.expect f - f x) + t^2) := by
      apply P.expect_mono
      intro x
      have hb : |t * (P.expect f - f x)| ≤ t := by
        rw [abs_mul, abs_of_nonneg ht]
        exact mul_le_of_le_one_right ht (mean_deviation P f hf x)
      have hs := (abs_le.mp (Real.abs_exp_sub_one_sub_id_le (hb.trans ht'))).2
      have hsq := pow_le_pow_left₀ (abs_nonneg _) hb 2
      rw [sq_abs] at hsq
      linarith
    _ = 1 + t^2 := by simp
    _ ≤ _ := by simpa [add_comm] using Real.add_one_le_exp (t^2)

omit [Fintype Ω] in
theorem OneChange.tail {m : ℕ} {f : (Fin (m+1) → Ω) → ℝ} (hf : OneChange f)
    (a : Ω) : OneChange (fun xs : Fin m → Ω => f (Fin.cons a xs)) := by
  intro i x y h
  apply hf i.succ
  intro j hj
  cases j using Fin.cases with
  | zero => simp
  | succ k => simpa using h k (fun e => hj (congrArg Fin.succ e))

theorem OneChange.head {m : ℕ} {f : (Fin (m+1) → Ω) → ℝ} (hf : OneChange f)
    (P : FiniteLaw (Fin m → Ω)) (a b : Ω) :
    P.expect (fun xs => f (Fin.cons a xs)) ≤ P.expect (fun xs => f (Fin.cons b xs)) + 1 := by
  rw [← P.expect_const 1, ← P.expect_add]
  apply P.expect_mono
  intro x
  apply hf 0
  intro j hj
  cases j using Fin.cases with
  | zero => contradiction
  | succ k => simp

theorem bounded_differences_mgf (P : FiniteLaw Ω) {m : ℕ} (f : (Fin m → Ω) → ℝ)
    (hf : OneChange f) {t : ℝ} (ht : 0 ≤ t) (ht' : t ≤ 1) :
    (iid P m).expect (fun x => exp (t * ((iid P m).expect f - f x))) ≤
      exp (m * t^2) := by
  induction m with
  | zero =>
    have h : f = fun _ => f Fin.elim0 := funext fun x => congrArg f (Subsingleton.elim _ _)
    rw [h]
    simp
  | succ m ih =>
    let g : Ω → ℝ := fun a => (iid P m).expect (fun xs => f (Fin.cons a xs))
    have hg : (iid P (m+1)).expect f = P.expect g := iid_cons _ _
    rw [hg, iid_cons]
    calc
      _ ≤ P.expect (fun a => exp (t * (P.expect g - g a)) * exp (m*t^2)) := by
        apply P.expect_mono
        intro a
        have h := mul_le_mul_of_nonneg_left (ih _ (hf.tail a))
          (exp_pos (t * (P.expect g - g a))).le
        rw [← FiniteLaw.expect_mul_left] at h
        refine le_trans (le_of_eq ?_) h
        apply FiniteLaw.expect_congr
        intro xs
        rw [← Real.exp_add]
        change exp _ = exp (t * (P.expect g - g a) + t * (g a - f (Fin.cons a xs)))
        congr 1
        ring
      _ = P.expect (fun a => exp (t * (P.expect g - g a))) * exp (m*t^2) :=
        P.expect_mul_right _ _
      _ ≤ exp (t^2) * exp (m*t^2) :=
        mul_le_mul_of_nonneg_right (one_coordinate_mgf P g (hf.head _) ht ht') (exp_pos _).le
      _ = _ := by rw [← Real.exp_add, Nat.cast_succ]; congr 1; ring

/-- The sublinear-cost implication in finite form. The reference law is a
product, while the planted law can couple all coordinates arbitrarily. -/
theorem entropy_transport (Q : FiniteLaw Ω) {m : ℕ} (P : FiniteLaw (Fin m → Ω))
    (hd : Dominated P (iid Q m)) (f : (Fin m → Ω) → ℝ) (hf : OneChange f)
    {t : ℝ} (ht : 0 ≤ t) (ht' : t ≤ 1) :
    t * ((iid Q m).expect f - P.expect f) ≤ KL P (iid Q m) + m * t^2 := by
  have h := transfer P (iid Q m) hd _ (bounded_differences_mgf Q f hf ht ht')
  simpa only [FiniteLaw.expect_mul_left, FiniteLaw.expect_sub, FiniteLaw.expect_const] using h

end ThreeSat
