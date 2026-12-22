module
public import ThreeSat.Alarm.Transport
import all ThreeSat.Alarm.Transport
@[expose] public section


/-! Clause propagation closes on moments linear in the mark.
The conditioning denominator cancels exactly. -/
open Filter Finset ThreeSat.Discrete Real ThreeSat.Network ThreeSat.Survey
open scoped Classical Topology
noncomputable section

namespace ThreeSat.Alarm

open Network.Plant

open MeasureTheory ThreeSat.Limits ThreeSat.Tree ThreeSat.Stability
open Binary.Construction

variable (S : Scheme) (n : ℕ)


def clauseRelay (k : ℕ) := raise (tries S n true k)

theorem clause_valid (k : ℕ) (u : Inside) (hu : Ready false u.v) :
    Valid (clauseRelay S n k u) := by
  change Valid (raise (alarm (S.H n) true k) u)
  rw [← clause_step (S.twins_H n) k u hu]
  exact ok_mean _ (run_ok act false (sent_ok _ _ (chain_ok _ _ _)))

theorem column_pow (i : ℕ) :
    (fresh S n false).E (fun u => (number false u).val^i) = power S n true i ^ 2 := by
  rw [fresh,Law.E_bind,← (S.tip false).E_const (power S n true i ^ 2)]
  apply Law.E_congr_pos; intro v hv
  have hh := Ready.of_tip hv
  simp only [Law.E_map,number,send_false hh,← prod_pow,Survey.val,Scheme.guess,Bool.not_false]
  rw [Network.iid,Law.batch_prod _ _ (fun _ x => (S.estimate true n x).val^i),prod_const,
    column hh]
  rfl

theorem clause_simplify (k i : ℕ) {u : Inside} (hu : Ready false u.v) :
    multiplier i (number false u)*clauseRelay S n k u =
      (∏ j ∈ u.v.rest, val u.p j ^ i *
        covered (val u.p j) (tries S n true k (u.t j))) - (number false u).val^(i+1) := by
  rw [multiplier,clauseRelay,raise,mul_assoc,mul_div_cancel₀ _ (sub_pos.mpr
    (number false u).2.2).ne',prod_mul_distrib,prod_pow,← send_false hu,pow_succ,mul_sub]
  rfl

theorem expanded (k i : ℕ) :
    (S.history true n).E (fun x => (S.estimate true n x).val ^ i *
      covered (S.estimate true n x) (tries S n true k x)) =
    power S n true (i+1) + flagged S n true k i := by
  rw [power,flagged,← Law.E_add]
  apply Law.E_congr; intro x
  rw [covered,prediction,multiplier,pow_succ]
  ring

theorem clause_exact (k i : ℕ) :
    (fresh S n false).E (fun u => multiplier i (number false u)*clauseRelay S n k u) =
    (power S n true (i+1) + flagged S n true k i)^2 - power S n true (i+1)^2 := by
  refine Eq.trans (Law.E_congr_pos _ fun u hu => clause_simplify S n k i (fresh_ready S n hu)) ?_
  rw [Law.E_sub,column_pow]
  apply congrArg (· - _)
  rw [fresh,Law.E_bind,← (S.tip false).E_const ((power S n true (i+1)+flagged S n true k i)^2)]
  apply Law.E_congr_pos; intro v hv
  simp only [Law.E_map,Survey.val,Scheme.guess,Bool.not_false]
  rw [Network.iid,Law.batch_prod _ _ (fun _ x => (S.estimate true n x).val ^ i *
    covered (S.estimate true n x) (tries S n true k x)),prod_const,
    column (Ready.of_tip hv),expanded]

theorem clause_error (k i : ℕ) :
    |flagged S n false k i - ((power S n true (i+1) + flagged S n true k i)^2 -
        power S n true (i+1)^2)| ≤ ((i:ℝ)+1)*S.spread false n := by
  rw [← clause_exact]
  exact flagged_error S n k i false (clause_valid S n k) (alarm_clause (supported S n) k)

end ThreeSat.Alarm
