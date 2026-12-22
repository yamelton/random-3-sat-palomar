module
public import ThreeSat.Approximation.Fields
import all ThreeSat.Approximation.Fields
@[expose] public section


/-! A clause sends the product of two independent messages.
On a path through the clause, a single fresh sibling remains. -/
open MeasureTheory Filter Finset ThreeSat.Discrete Real ThreeSat.Network
open ThreeSat.Survey ThreeSat.Limits ThreeSat.Weak ThreeSat.Tree ThreeSat.Degree
open scoped Classical Topology NNReal
noncomputable section

namespace ThreeSat.Approximation


open ThreeSat.Path Function

variable {v : Focus} {i : ℕ}

theorem sibling (hv : Ready false v) (hi : i ∈ v.rest) :
    ∃ j, v.rest.erase i = {j} :=
  card_eq_one.mp (by rw [card_erase_of_mem hi,column hv])

theorem send_column (hv : Ready false v) (hi : i ∈ v.rest)
    {j : ℕ} (hj : v.rest.erase i = {j}) (p : Rates) (s : Rate) :
    send false v (update p i s) = strength (s,p j) := by
  have hn := (mem_erase.mp (show j ∈ v.rest.erase i by simp [hj])).1
  apply Subtype.ext
  rw [send_false hv,← mul_prod_erase _ _ hi,hj,prod_singleton]
  simp [Survey.val,update_of_ne hn,strength]

def productLaw (P : Law Rate) := (P.prod P).map strength

theorem single {j : ℕ} (hj : v.rest.erase i = {j}) (P : Law Rate) (f : Rate → ℝ) :
    (Network.iid (v.rest.erase i) P).E (fun p => f (p j)) = P.E f :=
  Law.batch_choose _ (show j ∈ v.rest.erase i by simp [hj]) f

theorem column_law (F : Frame) (P : Law Rate) :
    Binary.fire F false P = productLaw P := by
  apply Law.ext; intro f
  rw [Binary.fire,Law.E_bind,← (F.tip false).E_const ((productLaw P).E f)]
  apply Law.E_congr_pos
  intro v hv
  have hr := Ready.of_tip hv
  obtain ⟨i,hi⟩ := hr.rest
  obtain ⟨j,hj⟩ := sibling hr hi
  rw [Law.E_map,Network.iid,Law.E_isolate _ hi,Law.E_comm]
  simp only [send_column hr hi hj]
  exact Law.E_congr P fun x => single hj P (fun z => f (strength (x,z)))

theorem column_push (S : Scheme) (D : Test) (s : Couple) :
    S.push false D s = 2 * (S.pool true).E (fun v => D (slot v s)) := by
  rw [Scheme.push,← (S.tip false).E_const (2 * _)]
  apply Law.E_congr_pos; intro v hv
  have hr := Ready.of_tip hv
  have he : 2 * (S.pool true).E (fun v => D (slot v s)) =
      ∑ _ ∈ v.rest, (S.pool true).E (fun v => D (slot v s)) := by
    rw [sum_const,nsmul_eq_mul,column hr]; norm_num
  rw [he]
  apply sum_congr rfl
  intro i hi
  obtain ⟨j,hj⟩ := sibling hr hi
  simp only [Scheme.duplicate,Scheme.insertAt,Scheme.scatter,send_column hr hi hj,
    S.L.exact_cl,Law.E_pure]
  exact single hj (S.pool true) (fun z => D (slot z s))

theorem product_cap (P : Law Rate) : (productLaw P).E invGap ≤ P.E invGap := by
  refine (Law.E_mono (P.prod P) fun z => mul_gap z.1 z.2).trans_eq ?_
  simp

theorem product_limit {T : Process} {P : ℕ → Law Rate} (hp : Limit P T.data.ν) :
    Limit (fun n => productLaw (P n)) (incoming T false) := by
  haveI : IsProbabilityMeasure ((T.data.ν.prod T.data.ν).map strength) := incoming_prob T false
  exact (hp.prod hp).map strength_cont

end ThreeSat.Approximation
