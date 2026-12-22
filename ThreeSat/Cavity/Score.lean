module
public import ThreeSat.Cavity.Compare
import all ThreeSat.Cavity.Compare
@[expose] public section


/-! Comparison to a product of posterior likelihoods. The approximating
density does not have to integrate to one. -/

open Finset Real ThreeSat.Discrete
open scoped Classical
noncomputable section

namespace ThreeSat.Cavity

def phi (x : ℝ) := x*log x
def modulus (B τ : ℝ) := 1+log B-log τ

variable {B τ x y : ℝ}

theorem mod_nn (hB : 1 ≤ B) (ht : 0 < τ) (hu : τ ≤ 1) : 0 ≤ modulus B τ := by
  unfold modulus
  linarith only [log_nonneg hB,log_nonpos ht.le hu]

theorem phi_support (hx : 0 < x) (hy : 0 ≤ y) :
    y*(1+log x) - x ≤ phi y := by
  rcases hy.eq_or_lt with h|h
  · simp [← h,phi,hx.le]
  have he := log_le_sub_one_of_pos (div_pos hx h)
  rw [Real.log_div hx.ne' h.ne'] at he
  have hh := mul_le_mul_of_nonneg_left he h.le
  rw [mul_sub _ (_/_) 1,mul_div_cancel₀ _ h.ne',mul_one] at hh
  unfold phi
  linarith only [hh]

theorem phi_upper (hB : 1 ≤ B) (ht : 0 < τ) (hu : τ ≤ 1)
    (hx : x ∈ Set.Icc (0:ℝ) B) (hy : 0 ≤ y) :
    phi x - phi y ≤ τ + modulus B τ * |x-y| := by
  have hp := ht.trans_le (le_max_left τ x)
  have he := phi_support hp hy
  have hi : phi x ≤ x*log (max τ x) := by
    rcases hx.1.eq_or_lt with h|h
    · simp [← h,phi]
    exact mul_le_mul_of_nonneg_left (log_le_log h (le_max_right _ _)) hx.1
  have ha : |1+log (max τ x)| ≤ modulus B τ := by
    rw [abs_le,modulus]
    constructor
    · linarith only [log_nonneg hB,log_le_log ht (le_max_left τ x)]
    · linarith only [log_nonpos ht.le hu,log_le_log hp (max_le (hu.trans hB) hx.2)]
  have hb := (le_abs_self ((1+log (max τ x))*(x-y))).trans
    ((abs_mul _ _).le.trans (mul_le_mul_of_nonneg_right ha (abs_nonneg _)))
  linarith only [he,hi,hb,max_le_add_of_nonneg ht.le hx.1]

theorem phi_continuity (hB : 1 ≤ B) (ht : 0 < τ) (hu : τ ≤ 1)
    (hx : x ∈ Set.Icc (0:ℝ) B) (hy : y ∈ Set.Icc (0:ℝ) B) :
    |phi x - phi y| ≤ τ + modulus B τ * |x-y| := by
  apply abs_le.mpr
  refine ⟨?_,phi_upper hB ht hu hx hy.1⟩
  rw [neg_le,neg_sub,abs_sub_comm]
  exact phi_upper hB ht hu hy hx.1

variable {Ω Γ : Type*}

theorem score_error (P : Law Ω) (hB : 1 ≤ B) (ht : 0 < τ) (hu : τ ≤ 1)
    {f g : Ω → ℝ} (hf : ∀ i, 0 < P.atom i → f i ∈ Set.Icc (0:ℝ) B)
    (hg : ∀ i, 0 < P.atom i → g i ∈ Set.Icc (0:ℝ) B) :
    |P.E (fun i => phi (f i)) - P.E (fun i => phi (g i))| ≤
      τ + modulus B τ * P.E (fun i => |f i-g i|) := by
  rw [← Law.E_sub,← Law.E_scale]
  conv_rhs => lhs; rw [← P.E_const τ]
  rw [← Law.E_add]
  exact (P.E_abs _).trans (P.E_mono_pos fun i hi => phi_continuity hB ht hu (hf i hi) (hg i hi))

def ratio (P U : Law Ω) (x : Ω) := P.atom x / U.atom x

theorem Cap.ratio_range {P U : Law Ω} (h : Cap P U B) (x : Ω) (hx : 0 < U.atom x) :
    ratio P U x ∈ Set.Icc (0:ℝ) B :=
  ⟨div_nonneg (P.atom_nn _) hx.le,(div_le_iff₀ hx).mpr (h x)⟩

theorem kl_integral {P U : Law Ω} (h : P.AC U) :
    P.KL U = U.E fun x => phi (ratio P U x) := by
  have hs : P.support ⊆ U.support := by simpa [Finset.subset_iff] using! h
  rw [Law.KL,Law.E_eq_on P U.support hs,U.E_eq]
  apply sum_congr rfl
  intro x hx
  rw [phi,ratio,← mul_assoc,mul_div_cancel₀ _ ((U.mem _).mp hx).ne']

theorem Cap.error {P U : Law Ω} (h : Cap P U B)
    (hB : 1 ≤ B) (ht : 0 < τ) (hu : τ ≤ 1) {f : Ω → ℝ}
    (hf : ∀ i, 0 < U.atom i → f i ∈ Set.Icc (0:ℝ) B) :
    |P.KL U - U.E (fun i => phi (f i))| ≤
      τ + modulus B τ * U.E (fun i => |ratio P U i - f i|) := by
  rw [kl_integral h.ac]
  exact score_error U hB ht hu h.ratio_range hf

end ThreeSat.Cavity
