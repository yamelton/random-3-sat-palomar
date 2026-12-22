module
public import ThreeSat.Law.Lists
import all ThreeSat.Law.Lists
@[expose] public section


/-!
Reveal independent random entries of a configuration, retaining the
public observation throughout. Sampling with replacement is intentional.
-/

open Finset Real
open scoped Classical
noncomputable section

namespace ThreeSat.Discrete.Pin
variable {Ω Γ ι K : Type*}
variable (P : Law Ω) (G : Ω → Γ) (X : ι → Ω → K) (R : Law ι)

def observe (xs : List ι) (x : Ω) := (G x,read X xs x)
def profile (t : ℕ) := (R.draws t).E fun xs => P.entropy (observe G X xs)

theorem read_append (xs ys : List ι) (x : Ω) :
    read X (xs ++ ys) x = read X xs x ++ read X ys x := List.map_append

theorem read_eq (xs ys : List ι) (x y : Ω) :
    read X (xs ++ ys) x = read X (xs ++ ys) y ↔
      read X xs x = read X xs y ∧ read X ys x = read X ys y := by
  induction xs with
  | nil => simp [read]
  | cons i xs ih =>
    change (X i x :: read X (xs ++ ys) x) = (X i y :: read X (xs ++ ys) y) ↔
      (X i x :: read X xs x) = (X i y :: read X xs y) ∧ _
    simp only [List.cons.injEq,ih,and_assoc]

theorem entropy_append (xs ys : List ι) :
    P.entropy (observe G X (xs ++ ys)) = P.entropy (observe G X xs) +
      P.condH (observe G X xs) (read X ys) := by
  rw [← Law.chain]
  apply Law.entropy_congr
  intro x y _ _
  simp only [observe,Prod.mk.injEq,read_eq,and_assoc]

theorem entropy_succ (xs : List ι) (i : ι) :
    P.entropy (observe G X (xs ++ [i])) =
      P.entropy (observe G X xs) + P.condH (observe G X xs) (X i) := by
  rw [← Law.chain]
  apply Law.entropy_congr
  intro x y _ _
  simp only [observe,Prod.mk.injEq,read_eq,and_assoc]
  simp [read]

theorem profile_append (t k : ℕ) :
    profile P G X R (t+k) = profile P G X R t + (R.draws t).E (fun xs =>
      (R.draws k).E (fun ys => P.condH (observe G X xs) (read X ys))) := by
  rw [profile,R.draws_append]
  simp only [entropy_append,Law.E_add,Law.E_const,profile]

theorem profile_succ (t : ℕ) :
    profile P G X R (t+1) = profile P G X R t + (R.draws t).E (fun xs =>
      R.E fun i => P.condH (observe G X xs) (X i)) := by
  rw [profile,R.draws_succ]
  simp only [entropy_succ,Law.E_add,Law.E_const,profile]

theorem profile_mono (t k : ℕ) : profile P G X R t ≤ profile P G X R (t+k) := by
  rw [profile_append]
  exact le_add_of_nonneg_right ((R.draws t).E_nonneg fun _ =>
    (R.draws k).E_nonneg fun _ => P.condH_nn _ _)

theorem profile_inc [Fintype K] (t : ℕ) :
    profile P G X R (t+1) - profile P G X R t ≤ log (Fintype.card K) := by
  rw [profile_succ,add_sub_cancel_left]
  exact (R.draws t).E_le fun _ _ => R.E_le fun _ _ => P.condH_bound _ _

theorem singles_mean (k : ℕ) :
    (R.draws k).E (fun ys => singles P X ys) = (k:ℝ) * R.E (fun i => P.entropy (X i)) := by
  induction k with
  | zero => simp [Law.draws,singles]
  | succ k ih =>
    simp only [Law.draws,Law.E_bind,Law.E_map,singles,Law.E_add,Law.E_const,Nat.cast_succ,ih]
    ring

theorem conditional_mean (k : ℕ) :
    (R.draws k).E (fun ys => (P.map G).E fun g => discrepancy (P.fiber G g) X ys) =
      k * R.E (fun i => P.condH G (X i)) - (R.draws k).E (fun ys => P.condH G (read X ys)) := by
  simp only [discrepancy_eq,Law.E_sub,Law.condH]
  congr 1
  rw [Law.E_comm]
  simp_rw [singles_mean]
  rw [Law.E_scale,Law.E_comm]

def error (t k : ℕ) := (R.draws t).E fun xs =>
  (R.draws k).E fun ys => (P.map (observe G X xs)).E fun g =>
    discrepancy (P.fiber (observe G X xs) g) X ys

theorem error_pos (t k : ℕ) : 0 ≤ error P G X R t k :=
  Law.E_nonneg _ fun _ => Law.E_nonneg _ fun _ => Law.E_nonneg _ fun _ => discrepancy_nn _ _ _

theorem error_eq (t k : ℕ) :
    error P G X R t k = k*(profile P G X R (t+1) - profile P G X R t) -
      (profile P G X R (t+k) - profile P G X R t) := by
  simp only [error,conditional_mean,Law.E_sub,Law.E_scale]
  rw [profile_succ,profile_append,add_sub_cancel_left,add_sub_cancel_left]

end ThreeSat.Discrete.Pin
