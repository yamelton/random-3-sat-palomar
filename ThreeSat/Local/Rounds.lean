module
public import ThreeSat.Local.Accuracy
import all ThreeSat.Local.Accuracy
public import ThreeSat.Network.Criterion
import all ThreeSat.Network.Criterion
@[expose] public section


/-! Simultaneous control of the peel loss and of the cost of planting.
Only channels depending on the A/non-A bit of the variable remain. -/
open Filter Finset ThreeSat.Discrete Real ThreeSat.Matching ThreeSat.Scale ThreeSat.Model
open scoped Classical Topology
noncomputable section

namespace ThreeSat.Network

variable {M : Type}

open Plant
variable {B η : ℝ} {G : Plant} {H : Advice}

def BinaryBound (G : Plant) (H : Advice) (D : ℝ) :=
  ∀ {M : Type} (L : Message M), Tied L →
    G.totalMI (inward true L) (inward false (advance false H L)) ≤ D

namespace Accurate
variable (h : Accurate G H B η)
include h

theorem scalar_step {w : Decision} (_hw : Blind w) (b : Bool) {f g : Point → ℝ}
    (hf : ∀ z, Valid (f z)) (hg : ∀ z, Valid (g z)) (he : ∀ z, g (mask z) = g z)
    {x : ℝ} (hx : G.slack f g (!b) ≤ x) :
    G.slack (G.hitRate b w (G.cross (!b) f)) (run w b (sendTest H (!b) g)) b ≤
      modulus B η (x+η) := by
  have hc := (G.send_cost H (!b) f hg he).trans (add_le_add hx (h.inside _))
  refine h.choose (G.tags.E_nonneg fun _ => abs_nonneg _) hc ?_
  exact fun _ ht => (G.hit_cost h.kids b w (G.cross_ok _ hf) (sent_ok _ _ hg) ht).trans
    (le_add_of_nonneg_right h.pos.le)

theorem peel {w : Decision} (hw : Blind w) (k : ℕ) :
    G.slack (G.test w k) (chain H w k) true ≤ budgetAt B η k := by
  induction k with
  | zero =>
    have he : G.test w 0 = chain H w 0 := rfl
    simpa only [slack,he,sub_self,abs_zero,Law.E_const] using h.budget_nn 0
  | succ k ih =>
    have ha := G.test_ok w k
    have hb := chain_ok H w k
    have hc := h.scalar_step hw false ha hb (chain_mask H hw k) ih
    rw [Plant.test_succ,chain,budgetAt]
    exact h.scalar_step hw true (G.hit_ok _ _ (G.cross_ok _ ha))
      (run_ok _ _ (sent_ok H _ hb)) (gate_mask hw _ _) hc

theorem food {w : Decision} (hw : Blind w) {k : ℕ} {a : ℝ}
    (ha : G.avg true (demand H w k) ≤ a) :
    G.loss w k ≤ B * (a + (budgetAt B η k + η)) := by
  have hp : 0 ≤ a := (G.tags.E_nonneg (fun _ => (demand_ok H w k _ _).1)).trans ha
  have hy := h.pos
  have hk := h.budget_nn k
  exact (G.loss_le H hw k).trans (mul_le_mul_of_nonneg_left
    (add_le_add ha (add_le_add (h.peel hw k) (h.inside true))) G.pos.le |>.trans
    (mul_le_mul_of_nonneg_right h.intensity (by positivity)))

theorem controlled {w : Decision} {k : ℕ} {a D τ : ℝ} (ht : τ ∈ Set.Ioc (0:ℝ) 1)
    (hw : Twins H w) (ha : G.avg true (demand H w k) ≤ a) (hd : BinaryBound G H D) :
    G.Controls (G.depth + (2*k+1)) (G.depth + (2*k+1)+1)
      (D + (B * τ + 2*B*logCharge τ *
        ((budgetAt B η k + a) + modulus B η (budgetAt B η k + a)))) := by
  intro M L
  let A := tie (refineSignal H (G.forget H L false) k)
  let n := G.depth + (2*k+1)
  let V := G.grow L n true
  let C := G.grow L (n+1) false
  let r := budgetAt B η k + a
  have he : G.deviation V (inward true A) ≤ r :=
    (G.deviation_add _ _ _).trans (add_le_add (h.variable_steps L k)
      ((hw.merge G _ k).trans ha))
  have hf : G.deviation C (inward false (advance false H A)) ≤ modulus B η r :=
    h.local_step false V A he
  have hp : 0 ≤ r := (G.tags.E_nonneg (fun _ => (Law.tv_range _ _).1)).trans he
  have hh := logCharge_nn ht
  have hu := h.B_pos
  refine le_trans (sub_le_iff_le_add.mp (G.change ht V C (inward true A)
    (inward false (advance false H A)))) ?_
  rw [add_comm]
  exact add_le_add (hd A (tie_spec _)) (add_le_add
    (mul_le_mul_of_nonneg_right h.alphabet ht.1.le)
    ((mul_le_mul_of_nonneg_left (add_le_add he hf) (by have := G.pos; positivity)).trans
      (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right
        (mul_le_mul_of_nonneg_left h.intensity (by norm_num : (0:ℝ) ≤ 2)) hh)
          (add_nonneg hp (h.next_nn r)))))

end Accurate
end ThreeSat.Network
