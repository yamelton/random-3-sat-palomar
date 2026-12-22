module
public import ThreeSat.Law.Slice
import all ThreeSat.Law.Slice
public import ThreeSat.Law.Pinning
import all ThreeSat.Law.Pinning
@[expose] public section


/-! Entropy cost of showing a few hidden entries. The entropy of
the positions is kept separate, since it is common to all profiles. -/

open Finset Real
open scoped Classical
noncomputable section

namespace ThreeSat.Discrete.Pin
variable {Ω Γ ι K : Type*}

def display (R : Law (List ι)) (P : Law Ω) (G : Ω → Γ) (X : ι → Ω → K) :=
  R.joint fun xs => P.map (observe G X xs)

variable (R : Law (List ι)) (P : Law Ω) (G : Ω → Γ) (X : ι → Ω → K)

theorem display_entropy : (display R P G X).H = R.H + R.E fun xs => P.entropy (observe G X xs) :=
  R.joint_H _

theorem display_more : R.H + P.entropy G ≤ (display R P G X).H := by
  rw [display_entropy]
  apply add_le_add_right
  apply R.E_ge
  intro xs _
  unfold observe
  rw [Law.chain]
  exact le_add_of_nonneg_right (P.condH_nn _ _)

theorem cost_read [Fintype K] (xs : List ι) :
    P.entropy (observe G X xs) ≤ P.entropy G + xs.length * log (Fintype.card K) := by
  induction xs using List.reverseRecOn with
  | nil =>
    simp only [List.length_nil,Nat.cast_zero,zero_mul,add_zero]
    exact (P.entropy_congr _ _ fun _ _ _ _ => by simp [observe,read]).le
  | append_singleton ys i ih =>
    rw [entropy_succ,List.length_append,List.length_singleton,Nat.cast_add,Nat.cast_one]
    linarith only [ih,P.condH_bound (observe G X ys) (X i)]

theorem display_le [Fintype K] :
    (display R P G X).H ≤ R.H + P.entropy G + R.E (fun xs => (xs.length:ℝ)) * log (Fintype.card K) := by
  have he := R.E_mono (cost_read P G X)
  rw [Law.E_add,Law.E_const,Law.E_mul] at he
  rw [display_entropy,add_assoc]
  exact add_le_add_right he _

theorem pin_mean (S : Law ι) (T : ℕ) [NeZero T] :
    (pins S T).E (fun xs => (xs.length:ℝ)) ≤ T := by
  have he (n : ℕ) : (S.draws n).E (fun xs => (xs.length:ℝ)) = n := by
    conv_rhs => rw [← (S.draws n).E_const (n:ℝ)]
    exact Law.E_congr_pos _ fun xs h => by rw [S.draws_length _ _ h]
  rw [pins,Law.E_bind]
  simp_rw [he]
  have hp := NeZero.pos T
  rw [Law.E_count,div_le_iff₀ (by positivity)]
  have hi := sum_le_sum (s := range T) fun i hi => (show (i:ℝ) ≤ T by
    exact_mod_cast (mem_range.mp hi).le)
  simpa only [sum_const,card_range,nsmul_eq_mul] using hi

theorem display_hidden {Ξ : Type*} (Z : Ω → Ξ) :
    (display R P (fun x => (G x,Z x)) X).H - (display R P G X).H =
    R.E fun xs => P.condH (observe G X xs) Z := by
  rw [display_entropy,display_entropy,add_sub_add_left_eq_sub,← Law.E_sub]
  apply R.E_congr
  intro xs
  rw [Law.condH_sub]
  congr 1
  apply P.entropy_congr
  intro x y _ _
  simp [observe,and_assoc,and_comm,and_left_comm]

end ThreeSat.Discrete.Pin
