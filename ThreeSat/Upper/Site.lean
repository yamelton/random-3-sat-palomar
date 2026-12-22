module
public import ThreeSat.Upper.Transforms
import all ThreeSat.Upper.Transforms
public import ThreeSat.Upper.UnaryEnd
import all ThreeSat.Upper.UnaryEnd
@[expose] public section


/-! Exact two-sign moments for a fixed number of unary steps. One signed
literal is hit uniformly. Every other signed literal stays unchanged. -/

open OAI.DilutedSpinGlass Finset Real
noncomputable section

namespace ThreeSat.Upper
variable {A : Type*} [Fintype A] {n : ℕ}

def Trial.gap (T : Trial A) (j : ℕ) :=
  (iid T.law 2).expect (fun y => (1 - T.product y)^j)

theorem Trial.gap_unit (T : Trial A) (j : ℕ) : T.gap j ∈ Set.Icc (0 : ℝ) 1 := by
  refine ⟨FiniteLaw.expect_nonneg _ (fun y =>
    pow_nonneg (sub_nonneg.mpr (T.product_unit y).2) _), ?_⟩
  apply le_trans _ (le_of_eq ((iid T.law 2).expect_const 1))
  apply FiniteLaw.expect_mono
  intro y
  exact pow_le_one₀ (sub_nonneg.mpr (T.product_unit y).2) (sub_le_self 1 (T.product_unit y).1)

def rate (T : Trial A) (n i j : ℕ) : ℝ :=
  1 + (T.gap i + T.gap j - 2) / (2*n)

theorem rate_unit [NeZero n] (T : Trial A) (i j : ℕ) : rate T n i j ∈ Set.Icc (0 : ℝ) 1 := by
  have hn : (1 : ℝ) ≤ n := by exact_mod_cast Nat.pos_of_ne_zero (NeZero.ne n)
  have he : (0 : ℝ) < 2*n := by linarith
  unfold rate
  constructor
  · rw [← neg_le_iff_add_nonneg', le_div_iff₀ he]
    linarith [(T.gap_unit i).1, (T.gap_unit j).1]
  · have hh : T.gap i + T.gap j - 2 ≤ 0 := by
      linarith [(T.gap_unit i).2, (T.gap_unit j).2]
    exact add_le_of_nonpos_right (div_nonpos_of_nonpos_of_nonneg hh he.le)

def monomial (h : Gaps n) (v : Fin n) (i j : ℕ) := h (v,false)^i * h (v,true)^j

theorem mono_update (h : Gaps n) (v : Fin n) (i j : ℕ) (l : Lit n) (p : ℝ) :
    monomial (update h l p) v i j =
      monomial h v i j * (1 +
        (if l = (v, false) then (1-p)^i - 1 else 0) +
        (if l = (v, true) then (1-p)^j - 1 else 0)) := by
  by_cases hf : l = (v, false)
  · subst l
    simp [monomial, update, mul_pow]
    ring
  by_cases ht : l = (v, true)
  · subst l
    simp [monomial, update, mul_pow]
    ring
  simp [monomial, update, hf, ht, Ne.symm hf, Ne.symm ht]

theorem uniform_atom [NeZero n] (l : Lit n) (x : ℝ) :
    (FiniteLaw.uniform : FiniteLaw (Lit n)).expect (fun j => if j = l then x else 0) =
      x/(2*n) := by
  simp [FiniteLaw.expect, FiniteLaw.uniform, Lit, Fintype.card_prod, div_eq_mul_inv, mul_comm]

theorem mono_expect [NeZero n] (T : Trial A) (h : Gaps n) (v : Fin n) (i j : ℕ) :
    (offers T FiniteLaw.uniform).expect
      (fun e => monomial (update h e.2 (T.product e.1)) v i j) =
      monomial h v i j * rate T n i j := by
  rw [offers, FiniteLaw.expect_bind]
  simp only [mono_update, FiniteLaw.expect_mul_left, FiniteLaw.expect_add,
    FiniteLaw.expect_const, uniform_atom, FiniteLaw.expect_div, FiniteLaw.expect_sub]
  unfold rate Trial.gap
  ring

def after (T : Trial A) (h : Gaps n) (d : ℕ) (v : Fin n) (i j : ℕ) :=
  monomial h v i j * (rate T n i j)^d

theorem after_step [NeZero n] (T : Trial A) (h : Gaps n) (d : ℕ)
    (v : Fin n) (i j : ℕ) :
    (offers T FiniteLaw.uniform).expect
      (fun e => after T (update h e.2 (T.product e.1)) d v i j) =
      after T h (d+1) v i j := by
  unfold after
  rw [FiniteLaw.expect_mul_right, mono_expect, pow_succ]
  ring

theorem site_evolution [NeZero n] (T : Trial A) (h : Gaps n) (d : ℕ)
    (v : Fin n) (a : ℝ) (H : ℕ) :
    (offers T FiniteLaw.uniform).expect
      (fun e => siteCut a H (after T (update h e.2 (T.product e.1)) d v)) =
      siteCut a H (after T h (d+1) v) := by
  rw [siteCut_expect]
  simp_rw [after_step]

theorem unary_evolution [NeZero n] (T : Trial A) {a : ℝ} (ha : 0 ≤ a)
    (H d : ℕ) (S : Background n) (h : Gaps n) (hs : UnaryBound a S h) :
    (∑ v, siteCut a H (after T h d v)) ≤
      (unary T FiniteLaw.uniform)^[d] (potential a) S := by
  induction d generalizing S h with
  | zero =>
    apply le_trans _ (hs.cost ha)
    refine sum_le_sum ?_
    intro i _
    have het : after T h 0 i = (fun j k => h (i,false)^j * h (i,true)^k) := by
      funext j k
      simp [after, monomial]
    rw [het]
    exact siteCut_le ha (hs.unit.conflict i) H
  | succ d ih =>
    rw [Function.iterate_succ_apply', unary]
    simp_rw [← site_evolution T h d, ← FiniteLaw.expect_fintype_sum]
    apply FiniteLaw.expect_mono
    intro e
    exact ih _ _ (hs.add e.2 (T.product_unit _).1 (T.product_unit _).2)

theorem unary_end [NeZero n] (T : Trial A) {a : ℝ} (ha : 0 ≤ a)
    (H d : ℕ) :
    n * siteCut a H (fun i j => (rate T n i j)^d) ≤
      (unary T FiniteLaw.uniform)^[d] (potential a) (pureCost (0 : Cost n)) := by
  have het (v : Fin n) : after T (fun _ => 1) d v = (fun i j => (rate T n i j)^d) := by
    funext j k
    simp [after, monomial]
  simpa only [het, sum_const, card_univ, Fintype.card_fin,
    nsmul_eq_mul] using unary_evolution T ha H d _ _ (initial_bound (n := n) ha)

end ThreeSat.Upper
