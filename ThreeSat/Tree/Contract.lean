module
public import ThreeSat.Tree.TreeMean
import all ThreeSat.Tree.TreeMean
@[expose] public section


/-! Apply the marked Poisson estimate to the exact support recursion. -/

open MeasureTheory Set ThreeSat.Stability
noncomputable section

namespace ThreeSat.Tree.Branch
variable {P : Process} (L : Branch P)

theorem risk_eq : L.step.G = ∫ z, Marks.risk P.K z ∂L.batch := by
  change (∫ x, weighted x ∂L.star.map node) = _
  rw [integral_map node_meas.aemeasurable weighted_meas.aestronglyMeasurable]
  have hi : Integrable (fun z => weighted (node z)) L.star :=
    bounded' (weighted_meas.comp node_meas) (fun _ => weighted_range _)
  rw [integral_prod_symm _ hi]
  apply integral_congr_ae
  refine ae_of_all _ ?_
  intro z
  rw [Marks.risk,Process.K,← integral_mul_const]
  apply integral_congr_ae
  refine ae_of_all _ ?_
  intro x
  change g (U (x,z.1)) * (fieldFree (x,z.1)*(1-z.2.val)) =
    fieldFree (x,z.1)*g (U (x,z.1)) * (1-z.2.val)
  ring

theorem price_at (m : Siblings) :
    (∫ z, marks.price P.K (m,z) ∂L.batch) = raw m * P.H (pairStrength m) := by
  let f : Factor → ℝ := fun y => marks.hit m * P.K (combine (marks.gap m) y)
  have hmf : Measurable f := measurable_const.mul (P.K_meas.comp
    (combine_meas.comp (measurable_const.prodMk measurable_id)))
  change (∫ z, f z.1 ∂L.batch) = _
  rw [← integral_map measurable_fst.aemeasurable hmf.aestronglyMeasurable,L.batch_fst]
  let v := pairStrength m
  have hi : Integrable (fun p => response p v) P.data.law :=
    bounded' (Process.response_at v) (fun p => response_range p v)
  rw [Process.H,integral_prod_symm _ hi,← integral_const_mul]
  apply integral_congr_ae
  refine ae_of_all _ ?_
  intro y
  dsimp only [f,Process.K]
  rw [← integral_const_mul,← integral_const_mul]
  apply integral_congr_ae
  refine ae_of_all _ ?_
  intro x
  change marks.hit m * weight (inserted (x,y) v) = raw m * response (x,y) v
  rw [weight_insert,← mul_assoc]
  exact congrArg (· * response (x,y) v) (marks_intensity m)

def reward (P : Process) (m : Siblings) := raw m * P.H (pairStrength m)

@[fun_prop] theorem reward_meas : Measurable (reward P) :=
  raw_meas.mul (P.H_meas.comp pair_meas)

theorem reward_range (m : Siblings) : reward P m ∈ Icc (0:ℝ) 2 := by
  have h := P.H_range (pairStrength m)
  exact ⟨mul_nonneg (raw_nonneg _) h.1,(mul_le_of_le_one_left h.1
    ((raw_le _).trans (sub_le_self _ (pairStrength m).2.1))).trans h.2⟩

theorem one_step : (1 + P.rate*(2*P.meanX*L.D + L.D^2)/2) * L.step.G ≤
      P.rate * (∫ m, reward P m ∂L.pairLaw) := by
  have h := marks.palm P.rate L.pairLaw P.K_meas P.K_range P.K_add
  have hi : Integrable (marks.price P.K) (L.pairLaw.prod L.batch) :=
    bounded' (marks.meas_price P.K_meas) (marks.price_range P.K_range)
  rw [L.intensity,← L.risk_eq,integral_prod _ hi] at h
  simp_rw [L.price_at] at h
  exact h

end ThreeSat.Tree.Branch
