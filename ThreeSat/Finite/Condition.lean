module
public import ThreeSat.Formula
import all ThreeSat.Formula
@[expose] public section


/-! Conditional laws on finite spaces. Null atoms and empty events are explicit. -/

open OAI.DilutedSpinGlass OAI.FixedClauseThreshold Finset Real
open scoped Classical

noncomputable section

namespace ThreeSat.Finite

variable {Ω Γ : Type*} [Fintype Ω] [Fintype Γ]

def mass (P : FiniteLaw Ω) (E : Ω → Prop) := P.expect fun x => if E x then 1 else 0

theorem mass_uniform [Nonempty Ω] (E : Ω → Prop) :
    mass FiniteLaw.uniform E = uniformProbability E := by
  rw [mass, uniform_expect, uniformProbability_eq_mean]

theorem mass_nonneg (P : FiniteLaw Ω) (E : Ω → Prop) : 0 ≤ mass P E :=
  P.expect_nonneg (by intro x; split <;> norm_num)

theorem mass_le_one (P : FiniteLaw Ω) (E : Ω → Prop) : mass P E ≤ 1 := by
  refine le_trans (b := P.expect (fun _ => 1)) (P.expect_mono ?_) (by simp)
  intro x
  split <;> norm_num

theorem expect_mono_pos (P : FiniteLaw Ω) {f g : Ω → ℝ}
    (h : ∀ x, 0 < P.weight x → f x ≤ g x) : P.expect f ≤ P.expect g := by
  apply sum_le_sum
  intro x _
  rcases (P.nonneg x).eq_or_lt with he|hp
  · simp [← he]
  exact mul_le_mul_of_nonneg_left (h _ hp) hp.le

theorem expect_congr_pos (P : FiniteLaw Ω) {f g : Ω → ℝ}
    (h : ∀ x, 0 < P.weight x → f x = g x) : P.expect f = P.expect g :=
  le_antisymm (expect_mono_pos P fun _ hp => (h _ hp).le)
    (expect_mono_pos P fun _ hp => (h _ hp).ge)

variable {P : FiniteLaw Ω} {E : Ω → Prop}

def given (P : FiniteLaw Ω) (E : Ω → Prop) (h : 0 < mass P E) : FiniteLaw Ω where
  weight x := if E x then P.weight x / mass P E else 0
  nonneg x := by split; exacts [div_nonneg (P.nonneg x) h.le, le_rfl]
  total := by
    conv_rhs => rw [← div_self h.ne']
    rw [show (mass P E / mass P E) =
        (∑ x, P.weight x * (if E x then 1 else 0)) / mass P E by rfl, Finset.sum_div]
    apply sum_congr rfl
    intro x _
    split <;> simp

theorem given_pos (h : 0 < mass P E) {x : Ω} :
    0 < (given P E h).weight x ↔ E x ∧ 0 < P.weight x := by
  by_cases hx : E x
  · simp [given, hx, lt_div_iff₀ h]
  · simp [given, hx]

theorem given_dominated (h : 0 < mass P E) : Dominated (given P E h) P :=
  fun _ hx => ((given_pos h).mp hx).2

theorem given_expect (h : 0 < mass P E) (f : Ω → ℝ) :
    (given P E h).expect f * mass P E = P.expect (fun x => if E x then f x else 0) := by
  rw [FiniteLaw.expect, Finset.sum_mul]
  apply sum_congr rfl
  intro x _
  by_cases hx : E x
  · simp [given,hx,div_mul_eq_mul_div, h.ne']
  · simp [given,hx]

theorem given_kl (h : 0 < mass P E) : KL (given P E h) P = -log (mass P E) := by
  rw [KL, ← (given P E h).expect_const (-log (mass P E))]
  apply expect_congr_pos
  intro x hx
  obtain ⟨he,hp⟩ := (given_pos h).mp hx
  dsimp only [given]
  rw [if_pos he, div_right_comm, div_self hp.ne', one_div, log_inv]

theorem given_bound (h : 0 < mass P E) {f : Ω → ℝ} {a : ℝ} (hb : ∀ x, E x → f x ≤ a) :
    (given P E h).expect f ≤ a := by
  rw [← (given P E h).expect_const a]
  exact expect_mono_pos _ fun _ hx => hb _ ((given_pos h).mp hx).1

theorem weight_le_mass (P : FiniteLaw Ω) (E : Ω → Prop) {x : Ω} (hx : E x) :
    P.weight x ≤ mass P E := by
  refine le_trans (b := P.weight x * (if E x then 1 else 0)) (by simp [hx]) ?_
  exact single_le_sum (f := fun y => P.weight y * if E y then 1 else 0)
    (fun y _ => mul_nonneg (P.nonneg y) (by split <;> simp)) (mem_univ x)

theorem weight_le_image (P : FiniteLaw Ω) (f : Ω → Γ) (x : Ω) :
    P.weight x ≤ (imageLaw P f).weight (f x) :=
  weight_le_mass P (fun z => f z = f x) rfl

theorem weight_le_one (P : FiniteLaw Ω) (x : Ω) : P.weight x ≤ 1 :=
  le_trans (weight_le_mass P (fun _ => True) (x := x) trivial) (mass_le_one _ _)

end ThreeSat.Finite
