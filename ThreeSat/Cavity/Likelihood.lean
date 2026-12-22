module
public import ThreeSat.Cavity.Increment
import all ThreeSat.Cavity.Increment
@[expose] public section


/-!
Continuity of average conditional relative entropy to a common reference
kernel. The estimate depends on a density bound but is independent of
the size of either alphabet.
-/

open Finset Real ThreeSat.Discrete
open scoped Classical
noncomputable section

namespace ThreeSat.Cavity

variable {Ω Γ : Type*}

def Cap (P U : Law Ω) (B : ℝ) : Prop := ∀ x, P.atom x ≤ B * U.atom x

theorem Cap.ac {P U : Law Ω} {B : ℝ} (h : Cap P U B) : P.AC U := by
  intro x hx
  rcases (U.atom_nn x).eq_or_lt with he|he
  · have hi := h x
    rw [← he,mul_zero] at hi
    exact False.elim (hx.not_ge hi)
  · exact he

def clip (P U : Law Ω) (τ : ℝ) (x : Ω) := log (max τ (P.atom x / U.atom x))

variable {P Q U : Law Ω} {B τ : ℝ}

theorem clip_self (h : P.AC U) (τ : ℝ) : P.KL U ≤ P.E (clip P U τ) :=
  P.E_mono_pos fun x hx => log_le_log (div_pos hx (h x hx)) (le_max_right _ _)

theorem clip_bound (ht : 0 < τ) (hu : τ ≤ 1) (hB : 1 ≤ B) (h : Cap P U B) (x : Ω) :
    |clip P U τ x| ≤ log B - log τ := by
  have hd : P.atom x / U.atom x ≤ B := by
    rcases (U.atom_nn x).eq_or_lt with he|he
    · rw [← he,div_zero]; linarith
    · exact (div_le_iff₀ he).mpr (h x)
  have he := lt_of_lt_of_le ht (le_max_left τ (P.atom x / U.atom x))
  rw [clip,abs_le]
  exact ⟨le_trans (by linarith only [log_nonneg hB]) (log_le_log ht (le_max_left _ _)),
    (log_le_log he (max_le (hu.trans hB) hd)).trans (by linarith only [log_nonpos ht.le hu])⟩

theorem clip_budget (P U : Law Ω) (ht : 0 < τ) :
    U.E (fun x => exp (clip P U τ x)) ≤ 1 + τ := by
  have he (x : Ω) (_ : x ∈ U.support) :
      U.atom x * exp (clip P U τ x) ≤ P.atom x + U.atom x*τ := by
    have hu := (U.mem x).mp ‹_›
    rw [clip,exp_log (ht.trans_le (le_max_left _ _))]
    exact (mul_le_mul_of_nonneg_left (max_le_add_of_nonneg ht.le
      (div_nonneg (P.atom_nn _) hu.le)) hu.le).trans_eq (by rw [mul_add,mul_div_cancel₀ _ hu.ne',add_comm])
  have hi := sum_le_sum he
  rw [sum_add_distrib,← sum_mul,U.total,one_mul] at hi
  rw [Law.E_eq]
  refine hi.trans (add_le_add_right ?_ _)
  rw [← P.total_on (s := P.support ∪ U.support) subset_union_left]
  exact sum_le_sum_of_subset_of_nonneg subset_union_right (fun x _ _ => P.atom_nn x)

theorem variational (h : P.AC U) (f : Ω → ℝ) :
    P.E f - P.KL U ≤ U.E (fun x => exp (f x)) - 1 := by
  have he (x : Ω) (_ : x ∈ P.support) :
      P.atom x*(f x-log (P.atom x/U.atom x)) ≤ U.atom x*exp (f x) - P.atom x := by
    have hp := (P.mem x).mp ‹_›
    have hu := h x hp
    have hl := log_le_sub_one_of_pos (div_pos (mul_pos hu (exp_pos (f x))) hp)
    rw [log_div (mul_pos hu (exp_pos _)).ne' hp.ne',log_mul hu.ne' (exp_pos _).ne',
      Real.log_exp] at hl
    have hh := mul_le_mul_of_nonneg_left hl hp.le
    rw [mul_sub _ (_/_) 1,mul_div_cancel₀ _ hp.ne',mul_one] at hh
    rw [log_div hp.ne' hu.ne']
    linarith only [hh]
  rw [Law.KL,← Law.E_sub,P.E_eq,U.E_eq_on (P.support ∪ U.support) subset_union_right]
  have hi := sum_le_sum he
  rw [sum_sub_distrib,P.total] at hi
  exact hi.trans (sub_le_sub_right
    (sum_le_sum_of_subset_of_nonneg subset_union_left
      (fun x _ _ => mul_nonneg (U.atom_nn x) (exp_pos _).le)) _)

theorem clip_comparison (h : P.AC U) (ht : 0 < τ) (Q : Law Ω) :
    P.E (clip Q U τ) ≤ P.KL U + τ := by
  linarith only [variational h (clip Q U τ),clip_budget Q U ht]

theorem KL_upper (h : Cap P U B) : P.KL U ≤ log B := by
  apply P.E_le
  intro x hx
  exact log_le_log (div_pos hx (h.ac x hx)) ((div_le_iff₀ (h.ac x hx)).mpr (h x))

end ThreeSat.Cavity
