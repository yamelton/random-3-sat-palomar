module
public import ThreeSat.Local.Identify
import all ThreeSat.Local.Identify
@[expose] public section


/-! A common continuity bound for all the finite-depth tests. The
number of extra steps is fixed before the accuracy tends to zero. -/
open Filter Finset ThreeSat.Discrete Real ThreeSat.Matching ThreeSat.Scale ThreeSat.Model
open scoped Classical Topology
noncomputable section

namespace ThreeSat.Network

variable {M : Type}

open Plant
variable {B η : ℝ} {G : Plant} {H : Advice}

def modulus (B η x : ℝ) := (1+B) * √(x+η) + η
def budgetAt (B η : ℝ) : ℕ → ℝ
  | 0 => modulus B η (2*√η)
  | k+1 => modulus B η (modulus B η (budgetAt B η k + η) + η)

@[fun_prop] theorem modulus_cont (B : ℝ) : Continuous (fun z : ℝ × ℝ => modulus B z.1 z.2) := by
  unfold modulus
  fun_prop

@[fun_prop] theorem budget_cont (B : ℝ) (k : ℕ) :
    Continuous (fun η => budgetAt B η k) := by
  induction k with
  | zero => simp only [budgetAt,modulus]; fun_prop
  | succ k ih => simp only [budgetAt,modulus]; fun_prop

@[simp] theorem budget_zero (B : ℝ) (k : ℕ) : budgetAt B 0 k = 0 := by
  induction k with
  | zero => simp [budgetAt,modulus]
  | succ k ih => simp [budgetAt,modulus,ih]

structure Accurate (G : Plant) (H : Advice) (B η : ℝ) : Prop where
  pos : 0 < η
  kids : G.Children B
  intensity : G.beta ≤ B
  alphabet : G.complexity ≤ B
  outside : G.noise H ≤ η
  inside : ∀ b, G.localError H b ≤ η

namespace Accurate
variable (h : Accurate G H B η)
include h

theorem B_pos : 0 < B := G.pos.trans_le h.intensity

theorem next_nn (x : ℝ) : 0 ≤ modulus B η x :=
  add_nonneg (mul_nonneg (add_nonneg zero_le_one h.B_pos.le) (sqrt_nonneg _)) h.pos.le

theorem budget_nn (k : ℕ) : 0 ≤ budgetAt B η k := by
  cases k <;> exact h.next_nn _

theorem choose {a c x : ℝ} (hc : 0 ≤ c) (hx : c ≤ x)
    (ha : ∀ t : ℝ, 0 < t → a ≤ t*c + B/t + η) : a ≤ modulus B η x := by
  have hp : 0 < x+η := add_pos_of_nonneg_of_pos (hc.trans hx) h.pos
  have ht := sqrt_pos.mpr hp
  have hh := ha (√(x+η))⁻¹ (inv_pos.mpr ht)
  rw [div_inv_eq_mul] at hh
  have he : (√(x+η))⁻¹ * c ≤ √(x+η) := (inv_mul_le_iff₀ ht).mpr (by
    rw [mul_self_sqrt hp.le]; linarith only [hx,h.pos])
  unfold modulus
  linarith only [hh,he]

theorem local_step (b : Bool) (K : Kernel M) (L : Message M) {x : ℝ}
    (hx : G.deviation K (inward (!b) L) ≤ x) :
    G.deviation (G.fire b K) (inward b (advance b H L)) ≤ modulus B η x := by
  refine h.choose (G.tags.E_nonneg fun _ => (Law.tv_range _ _).1) hx ?_
  exact fun _ ht => (G.advance_cost h.kids H b K L ht).trans (add_le_add le_rfl (h.inside b))

theorem boundary (L : Bool → Kernel M) (b : Bool) :
    G.deviation (G.grow L G.depth b) (inward b (G.forget H L b)) ≤ 2*√η := by
  have he := (G.exterior H L b).trans (mul_le_mul_of_nonneg_left h.outside (by norm_num))
  exact le_of_sq_le_sq ((he.trans_eq (by rw [mul_pow,sq_sqrt h.pos.le]; norm_num)))
    (by positivity)

theorem variable_steps (L : Bool → Kernel M) (k : ℕ) :
    G.deviation (G.grow L (G.depth + (2*k+1)) true)
      (inward true (refineSignal H (G.forget H L false) k)) ≤ budgetAt B η k := by
  induction k with
  | zero =>
    simp only [grow,refineSignal,budgetAt]
    exact h.local_step _ _ _ (h.boundary L false)
  | succ k ih =>
    rw [show G.depth + (2*(k+1)+1) = G.depth + (2*k+1)+1+1 by omega,grow,grow,
      refineSignal,budgetAt]
    refine h.local_step _ _ _ (le_trans ?_ (le_add_of_nonneg_right h.pos.le))
    exact h.local_step _ _ _ (ih.trans (le_add_of_nonneg_right h.pos.le))

end Accurate
end ThreeSat.Network
