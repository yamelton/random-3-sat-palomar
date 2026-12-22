module
public import ThreeSat.Gain.Finite
import all ThreeSat.Gain.Finite
@[expose] public section


/-! The two inputs of a warning and the three inputs of a clause. -/
open MeasureTheory Filter Finset ThreeSat.Discrete Real ThreeSat.Network
open ThreeSat.Survey ThreeSat.Limits
open scoped Classical Topology NNReal
noncomputable section

namespace ThreeSat.Gain

open ThreeSat.Info

open ThreeSat.Path


variable (F : Frame) (P : Law Reading)

theorem product_E (s : Finset ℕ) (i j : ℕ) :
    (Network.iid s P).E (fun t =>
      (∏ k ∈ s, X (t k))^i * (∏ k ∈ s, x (t k))^j) =
      (empirical P).c i j ^ s.card := by
  simp only [← prod_pow,← prod_mul_distrib]
  rw [Network.iid,Law.batch_prod _ _ (fun _ z => X z^i*x z^j),prod_const,c_empirical]
  rfl

theorem clause (i j : ℕ) :
    (trial F false P).c i j = (empirical P).clause.c i j := by
  rw [trial,c_empirical,verify,Law.E_bind,Experiment.clause_c,
    ← (F.vertex false).E_const ((empirical P).c i j ^ 3)]
  apply Law.E_congr_pos; intro a ha
  have hh : Good false a := fun _ => F.three a ha
  simp only [Law.E_map,mixed,tuple_x hh,tuple_X hh,charge,Bool.false_eq_true,if_false,sub_sub_cancel]
  exact (product_E P a.ports i j).trans (by rw [Board.ports,card_range,F.three _ ha])

theorem square (i j : ℕ) :
    (empirical (Binary.square F P)).c i j = (empirical P).warning.c i j := by
  rw [c_empirical,Binary.square,Law.E_bind,Experiment.warning_c,
    ← (F.tip false).E_const ((empirical P).c i j ^ 2)]
  apply Law.E_congr_pos; intro v hv
  have hh := Ready.of_tip hv
  refine Eq.trans ?_ ((product_E P v.rest i j).trans (by rw [column hh]))
  rw [Law.E_map]
  apply Law.E_congr; intro t
  simp [mixed,Binary.multiply,product,hh.rest,x,X,Survey.val]

theorem square_budget : budget (empirical (Binary.square F P)) ≤ budget (empirical P) := by
  rw [budget_empirical,budget_empirical]
  have he : (Binary.square F P).map Prod.fst = Binary.fire F false (P.map Prod.fst) := by
    apply Law.ext; intro f
    simp only [Binary.square,Binary.fire,Law.E_bind,Law.E_map]
    exact Law.E_congr _ fun v => Binary.iid_send false P Prod.fst v f
  rw [he]; exact Binary.and_cap _ _

theorem calibrates (E H : Experiment) (he : ∀ i j, E.c i j = H.c i j)
    (h : H.Calibrated) : E.Calibrated := by
  intro l
  rw [← Experiment.c_zero,he,he,h,Experiment.c_zero]

theorem clause_calibrated (hf : Binary.fair P) : (trial F false P).Calibrated :=
  calibrates _ _ (clause F P) ((calibrated P hf).power 2)

theorem square_calibrated (hf : Binary.fair P) : (empirical (Binary.square F P)).Calibrated :=
  calibrates _ _ (square F P) ((calibrated P hf).power 1)

end ThreeSat.Gain
