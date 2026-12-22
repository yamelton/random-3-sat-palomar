module
public import ThreeSat.Scale.Profile
import all ThreeSat.Scale.Profile
@[expose] public section


/-! Discrete integration by parts for the same coordinates. -/
open Finset ThreeSat.Discrete Real
open scoped Classical
noncomputable section

namespace ThreeSat.Scale
variable {ι : Type*} {v : ι → ℝ}

def fluct (N : ℕ) (v : ι → ℝ) (i : ι) (x : Vec ι) := (x i:ℝ) - N * v i
def centered (N : ℕ) (v : ι → ℝ) (i : ι) (h : Vec ι → ℝ) (x : Vec ι) := fluct N v i x * h x

theorem balance_run (hv : valid v) (i : ι) (l : List ι) (h : Vec ι → ℝ) :
    (run v l).E (centered (l.count i) v i h) = (1-v i) * (run v l).E (part i h) := by
  induction l generalizing h with
  | nil => simp [run,centered,fluct,part]
  | cons j l ih =>
    rw [run_E hv,run_E hv]
    by_cases hj : j = i
    · subst j
      have h₀ : centered (l.count i + 1) v i h ∘ inc i =
          fun x => centered (l.count i) v i (h ∘ inc i) x + (1-v i) * (h ∘ inc i) x := by
        ext x
        simp [centered,fluct]
        ring
      have h₁ : centered (l.count i + 1) v i h =
          fun x => centered (l.count i) v i h x - v i * h x := by
        ext x
        simp [centered,fluct]
        ring
      have h₂ : part i h ∘ inc i =
          fun x => part i (h ∘ inc i) x + ((h ∘ inc i) x - h x) := by
        ext x
        simp only [Function.comp_apply,part_grow,ite_true]
      rw [List.count_cons_self,h₀,h₁,h₂]
      simp only [Law.E_add,Law.E_sub,Law.E_scale,ih]
      ring
    · have h₀ : centered (l.count i) v i h ∘ inc j = centered (l.count i) v i (h ∘ inc j) := by
        ext x
        simp [centered,fluct,inc_diff hj]
      have h₁ : part i h ∘ inc j = part i (h ∘ inc j) := by
        ext x
        simp [part_grow,hj]
      rw [List.count_cons_of_ne hj,h₀,h₁,ih,ih]
      ring

variable [Fintype ι]

theorem balance (hv : valid v) (N : ℕ) (i : ι) (h : Vec ι → ℝ) :
    (profile N v).E (fun x => fluct N v i x * h x) =
    (1-v i) * (profile N v).E (part i h) := by
  have H := balance_run hv i (trials ι N) h
  rw [trials_count] at H
  exact H

theorem mean (hv : valid v) (N : ℕ) (i : ι) :
    (profile N v).E (fun x => (x i:ℝ)) = N * v i := by
  have he : part i (fun _ => 1) = fun _ => 0 := by ext; simp [part,Δ]
  simpa [fluct,he,sub_eq_zero] using balance hv N i (fun _ => 1)

theorem variance (hv : valid v) (N : ℕ) (i : ι) :
    (profile N v).E (fun x => fluct N v i x ^ 2) = (1-v i) * (N * v i) := by
  have he : part i (fluct N v i) = fun x => (x i:ℝ) := by
    funext x
    by_cases hx : x i = 0
    · simp [part,hx]
    rw [part,Δ,fluct,fluct,dec_self,Nat.cast_sub (Nat.one_le_iff_ne_zero.mpr hx)]
    push_cast
    ring
  simpa only [sq,he,mean hv] using balance hv N i (fluct N v i)

theorem var_le (hv : valid v) (N : ℕ) (i : ι) :
    (profile N v).E (fun x => fluct N v i x ^ 2) ≤ N := by
  rw [variance hv]
  exact (mul_le_of_le_one_left (mul_nonneg (by positivity) (hv i).1)
    (sub_le_self _ (hv i).1)).trans (mul_le_of_le_one_right (by positivity) (hv i).2)

theorem deviation (hv : valid v) (N : ℕ) (i : ι) :
    (profile N v).E (fun x => |fluct N v i x|) ≤ √N := by
  apply le_sqrt_of_sq_le
  apply ((profile N v).E_sq _).trans
  simpa only [sq_abs] using var_le hv N i

end ThreeSat.Scale
