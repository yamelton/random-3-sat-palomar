module
public import ThreeSat.Lower
import all ThreeSat.Lower
@[expose] public section


/-!
The uniform list of distinct proper clauses is the independent model
conditioned on injectivity. This also covers a uniformly chosen set of
clauses when their order is immaterial.
-/

open Filter OAI.FixedClauseThreshold
open scoped Classical
noncomputable section

namespace ThreeSat

namespace Distinct

variable {α : Type*} [Fintype α]

theorem injective_prob (m : ℕ) :
    uniformProbability (fun f : Fin m → α => Function.Injective f) =
    ((Fintype.card α).descFactorial m : ℝ) / (Fintype.card α : ℝ)^m := by
  let e : { f : Fin m → α // Function.Injective f } ≃ (Fin m ↪ α) :=
    ⟨fun f => ⟨f.1,f.2⟩, fun f => ⟨f,f.injective⟩, fun _ => rfl, fun _ => rfl⟩
  unfold uniformProbability
  rw [Fintype.card_fun, Fintype.card_fin, Nat.cast_pow]
  congr 2
  refine Eq.trans (b := Fintype.card (Fin m ↪ α)) ?_ ?_
  · convert Fintype.card_congr e using 2
  rw [Fintype.card_embedding_eq, Fintype.card_fin]

/-- A birthday bound with a spare factor of two. -/
theorem falling_bound (N m : ℕ) (hN : 0 < N) :
    1 - (m : ℝ)^2 / N ≤ (N.descFactorial m : ℝ) / (N : ℝ)^m := by
  have hp : (0 : ℝ) < N := by exact_mod_cast hN
  induction m with
  | zero => simp
  | succ m ih =>
    rw [Nat.descFactorial_succ, Nat.cast_mul, pow_succ (N:ℝ), Nat.cast_succ]
    by_cases h : m ≤ N
    · have h' : (m:ℝ) ≤ N := by exact_mod_cast h
      rw [Nat.cast_sub h, mul_comm _ (N:ℝ), ← div_mul_div_comm]
      refine le_trans ?_ (mul_le_mul_of_nonneg_left ih
        (div_nonneg (sub_nonneg.mpr h') hp.le))
      field_simp
      nlinarith [mul_nonneg (sq_nonneg (m:ℝ)) (Nat.cast_nonneg (α := ℝ) m)]
    · apply le_trans (b := (0:ℝ))
      · have hm : (N:ℝ) < m := by exact_mod_cast (lt_of_not_ge h)
        rw [sub_nonpos, le_div_iff₀ hp]
        nlinarith
      · positivity

theorem proper_card_bound (n : ℕ) (hn : 4 ≤ n) :
    (n:ℝ)^3/4 ≤ (Fintype.card (ProperClause n 3) : ℝ) := by
  have hc : n.descFactorial 3 ≤ Fintype.card (ProperClause n 3) := by
    rw [Nat.descFactorial_eq_factorial_mul_choose, card_properClause, mul_comm]
    exact Nat.mul_le_mul_left _ (by decide)
  have hc' : (n.descFactorial 3 : ℝ) ≤ Fintype.card (ProperClause n 3) := by exact_mod_cast hc
  apply le_trans _ hc'
  rw [Nat.descFactorial_succ, Nat.descFactorial_succ, Nat.descFactorial_succ]
  simp [Nat.cast_sub (show 2 ≤ n by omega), Nat.cast_sub (show 1 ≤ n by omega)]
  have hn' : 4 ≤ (n:ℝ) := by exact_mod_cast hn
  have h := mul_le_mul (by linarith : (n:ℝ)/2 ≤ n-2) (by linarith : (n:ℝ)/2 ≤ n-1)
    (by positivity) (by linarith)
  nlinarith [mul_le_mul_of_nonneg_right h (Nat.cast_nonneg (α := ℝ) n)]

theorem distinct_limit (c : ℝ) (hc : 0 ≤ c) :
    Tendsto (fun n : ℕ => uniformProbability
      (fun f : Fin ⌊c * n⌋₊ → ProperClause n 3 => Function.Injective f)) atTop (nhds 1) := by
  have lim : Tendsto (fun n : ℕ => 1 - 4*c^2/(n:ℝ)) atTop (nhds 1) := by
    simpa using (tendsto_const_nhds (x := (1:ℝ))).sub
      (tendsto_const_nhds.div_atTop (a := 4*c^2) tendsto_natCast_atTop_atTop)
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le' lim tendsto_const_nhds ?_
    (Eventually.of_forall fun _ => uniformProbability_le_one _)
  filter_upwards [eventually_ge_atTop (4:ℕ)] with n hn
  have hn' : 0 < (n:ℝ) := by exact_mod_cast (show 0 < n by omega)
  have hcard := proper_card_bound n hn
  have hp : 0 < (Fintype.card (ProperClause n 3):ℝ) := lt_of_lt_of_le (by positivity) hcard
  rw [injective_prob]
  refine le_trans ?_ (falling_bound _ _ (by exact_mod_cast hp))
  apply sub_le_sub_left
  apply le_trans (div_le_div₀ (sq_nonneg _)
    (pow_le_pow_left₀ (Nat.cast_nonneg _) (Nat.floor_le (mul_nonneg hc hn'.le)) 2)
    (by positivity : (0:ℝ) < (n:ℝ)^3/4) hcard)
  field_simp
  linarith

theorem inter_lower [Nonempty α] (p q : α → Prop) :
    uniformProbability p - (1-uniformProbability q) ≤
      uniformProbability (fun x => p x ∧ q x) := by
  rw [← uniformProbability_not]
  simp only [uniformProbability_eq_mean]
  rw [← uniformMean_sub]
  apply uniformMean_mono
  intro x
  by_cases a : p x <;> by_cases b : q x <;> simp [a,b]

end Distinct

def distinctSATProbability (n m : ℕ) : ℝ :=
  uniformProbability (fun f : Fin m → ProperClause n 3 => Satisfiable f ∧ Function.Injective f) /
    uniformProbability (fun f : Fin m → ProperClause n 3 => Function.Injective f)

theorem distinct_transfer {c L : ℝ} (hc : 0 ≤ c)
    (h : Tendsto (fun n : ℕ => properSATProbability n 3 ⌊c * n⌋₊) atTop (nhds L)) :
    Tendsto (fun n : ℕ => distinctSATProbability n ⌊c * n⌋₊) atTop (nhds L) := by
  have hd := Distinct.distinct_limit c hc
  have lo := h.sub (tendsto_const_nhds (x := (1:ℝ)) |>.sub hd)
  rw [sub_self, sub_zero] at lo
  have hi : Tendsto (fun n : ℕ => uniformProbability (fun f : Fin ⌊c * n⌋₊ → ProperClause n 3 =>
      Satisfiable f ∧ Function.Injective f)) atTop (nhds L) := by
    refine tendsto_of_tendsto_of_tendsto_of_le_of_le' lo h ?_ ?_
    · filter_upwards [eventually_ge_atTop 3] with n hn
      letI : Nonempty (ProperClause n 3) := nonempty_properClause hn
      exact Distinct.inter_lower _ _
    · exact Eventually.of_forall fun n => uniformProbability_mono
        (q := fun f : Fin ⌊c * n⌋₊ → ProperClause n 3 => Satisfiable f) (fun _ a => a.1)
  simpa only [div_one, distinctSATProbability] using! hi.div hd one_ne_zero

def DistinctThreshold (r : ℝ) : Prop :=
  (∀ c : ℝ, 0 ≤ c → c < r →
    Tendsto (fun n : ℕ => distinctSATProbability n ⌊c * n⌋₊) atTop (nhds 1)) ∧
  (∀ c : ℝ, r < c →
    Tendsto (fun n : ℕ => distinctSATProbability n ⌊c * n⌋₊) atTop (nhds 0))

theorem IsThreshold.distinct {r : ℝ} (h : IsThreshold r) : DistinctThreshold r :=
  ⟨fun c hc hcr => distinct_transfer hc (h.2.1 c hc hcr),
    fun c hcr => distinct_transfer (h.1.trans hcr).le (h.2.2 c hcr)⟩

end ThreeSat
