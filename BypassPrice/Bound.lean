module
public import BypassPrice.Blocks
import all BypassPrice.Blocks
@[expose] public section


/-! Sum the dual residuals, keeping the nonnegative contributions
outside the distinguished columns. Apply the finite spending bound
to recover the cost of the original experiment. -/

open Finset ThreeSat ThreeSat.Stability ThreeSat.Info
noncomputable section
namespace BypassFinite
namespace Dual

set_option maxHeartbeats 420000
set_option maxRecDepth 8192

theorem combined {E : Experiment} (h : E.Calibrated) {d : Plan} {L z : ℕ → ℝ}
    {C : ℕ → ℕ → ℝ} (v : d.Valid L C)
    (hb : ∀ j, j < d.J → E.b (j+1) ≤ B j)
    (hnn : ∀ j, 0 ≤ z j)
    (hz : ∀ j, j < d.J → z j * B j ≤ L j)
    (hr : ∀ j, d.J ≤ j → z j * E.b (j+1) ≤ 1)
    {n : ℕ} (hn : 2^d.N ≤ n) (hj : d.J ≤ n) :
    d.Y * d.linear E.warning - d.charge L C ≤ ∑ j ∈ range n, accum (slack E z j) n := by
  rw [Plan.linear,sum_comm]
  change d.Y * (∑ j ∈ range d.J, linearColumn d E.warning j) -
    (∑ j ∈ range d.J, columnCharge d L C j) ≤ _
  rw [mul_sum,← sum_sub_distrib]
  refine le_trans (sum_le_sum (fun j h' => column h v (mem_range.mp h')
    (hb j (mem_range.mp h')) (hz j (mem_range.mp h')) hn)) ?_
  apply sum_le_sum_of_subset_of_nonneg (range_mono hj)
  intro j _ hj'
  have hg : d.J ≤ j := le_of_not_gt (fun e => hj' (mem_range.mpr e))
  exact sum_nonneg fun i _ =>
    mul_nonneg (weight_pos i).le (other_price h (hnn j) (hr j hg) i)

theorem collect (E : Experiment) (z : ℕ → ℝ) (n : ℕ) :
    (∑ j ∈ range n, accum (slack E z j) n) =
    4 * (∑ j ∈ range n, Thin.spent E n j) -
    ∑ i ∈ range n, ∑ j ∈ range n, weight i * z j * E.warning.deficit i j ^ 2 := by
  conv_rhs => rhs; rw [sum_comm]
  rw [mul_sum,← sum_sub_distrib]
  refine sum_congr rfl fun j _ => ?_
  rw [Thin.spent,mul_sum,← sum_sub_distrib]
  refine sum_congr rfl fun i _ => ?_
  rw [slack,Experiment.bill]
  ring

end Dual

theorem price_bound : PriceClaim := by
  intro E h d L C v hb z hnn hz hr n hn hj
  have h₁ := Dual.combined h v hb hnn hz hr hn hj
  rw [Dual.collect] at h₁
  have h₂ := Thin.spent_le h n n
  linarith only [h₁,h₂]

#print axioms price_bound
end BypassFinite
