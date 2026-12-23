module
public import Unified.MellinShift
import all Unified.MellinShift
@[expose] public section


/-! Equivalence of the binomial sign sum and repeated shifts, also for
functions of a fixed asymmetric background. -/
noncomputable section
namespace Stationarity.PoissonMix
open MeasureTheory Set Filter Signs AddClause
variable {Q R : Law} {d : ℕ} {f : Pair → ℝ}

def signs (g : Table) (n : ℕ) :=
  ∑ p ∈ Finset.HasAntidiagonal.antidiagonal n, (Nat.choose n p.1 : ℝ) / 2^n * g p.1 p.2
theorem signs_swap (g : Table) (n : ℕ) :
    signs (fun i j => g j i) n = signs g n := by
  unfold signs
  conv_rhs => rw [← Finset.Nat.sum_antidiagonal_swap]
  refine Finset.sum_congr rfl fun p hp => ?_
  have e := Finset.HasAntidiagonal.mem_antidiagonal.mp hp
  have k : Nat.choose n p.1 = Nat.choose n p.2 := by rw [← e]; exact Nat.choose_symm_add
  simp only [Prod.fst_swap,Prod.snd_swap,k]

theorem signs_add (g h : Table) (n : ℕ) :
    signs (fun i j => g i j + h i j) n = signs g n + signs h n := by
  simp only [signs,mul_add,Finset.sum_add_distrib]

theorem signs_succ (g : Table) (n : ℕ) :
    signs g (n+1) = signs (fun i j => 1/2 * (g (i+1) j + g i (j+1))) n := by
  have e : signs (fun i j => g i j + g j i) (n+1) =
      signs (fun i j => g (i+1) j + g j (i+1)) n :=
    fair_sign (g := fun i j => g i j + g j i) (fun i j => add_comm _ _) n
  rw [signs_add,signs_add, signs_swap g, signs_swap (fun i j => g i (j+1))] at e
  have h : ∀ h : Table, signs (fun i j => 1/2 * h i j) n = 1/2 * signs h n := by
    intro h
    simp only [signs,Finset.mul_sum,mul_left_comm (1/2:ℝ)]
  rw [h, signs_add]
  linarith

theorem Controlled.flip (h : Controlled f) : Controlled (fun z => f z.swap) := by
  obtain ⟨K,hK,k⟩ := h.bound
  refine ⟨h.meas.comp measurable_swap,K,hK,fun z => ?_⟩
  simpa only [gauge_swap] using k z.swap

theorem addLeft_row (d : ℕ) (hp : PriorSurvival Q) (h : Controlled f) (i j : ℕ) :
    Integrable (addLeft d Q f) (pairLaw d Q i j) ∧
    (∫ z, addLeft d Q f z ∂pairLaw d Q i j) = ∫ z, f z ∂pairLaw d Q (i+1) j := by
  have hi := h.integrable (gauge_row hp d (i+1) j)
  rw [pairLaw, ← joined_row, ← insert_law,integrable_map_measure
    h.meas.aestronglyMeasurable insert_m.aemeasurable] at hi
  refine ⟨hi.integral_prod_left,?_⟩
  conv_rhs =>
    rw [pairLaw, ← joined_row, ← insert_law,integral_map
      insert_m.aemeasurable h.meas.aestronglyMeasurable,
      integral_prod (fun z : Pair × Square => f (insert z)) hi]
  rfl

theorem addRight_row (d : ℕ) (hp : PriorSurvival Q) (h : Controlled f) (i j : ℕ) :
    let F (z : Pair) := ∫ p, f (merge z (0,p)) ∂(warning d Q : Measure Square)
    Integrable F (pairLaw d Q i j) ∧
    (∫ z, F z ∂pairLaw d Q i j) = ∫ z, f z ∂pairLaw d Q i (j+1) := by
  intro F
  have E : F = fun z : Pair => addLeft d Q (fun y => f y.swap) z.swap := by
    funext z; simp [F,addLeft,insert,merge,glue_zero]
  obtain ⟨hi,he⟩ := addLeft_row d hp h.flip j i
  rw [E]
  constructor
  · rw [pairLaw, ← Measure.prod_swap] at hi
    exact hi.comp_measurable measurable_swap
  · rw [pairLaw,pairLaw, integral_prod_swap (addLeft d Q (fun y => f y.swap))]
    exact he.trans (integral_prod_swap f)

theorem shift_conditioned (d : ℕ) (hp : PriorSurvival Q) (h : Controlled f) (n : ℕ) :
    conditioned d Q f (n+1) = conditioned d Q (shift (kick d Q) f) n := by
  change signs (fun i j => ∫ z, f z ∂pairLaw d Q i j) (n+1) = _
  rw [signs_succ,signs,conditioned]
  refine Finset.sum_congr rfl fun p _ => ?_
  obtain ⟨hl,el⟩ := addLeft_row d hp h p.1 p.2
  obtain ⟨hr,er⟩ := addRight_row d hp h p.1 p.2
  simp_rw [kick_eq d hp h]
  rw [integral_const_mul, integral_add hl hr, el,er]

end Stationarity.PoissonMix
