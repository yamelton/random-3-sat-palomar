module
public import Direct.Fields
import all Direct.Fields
@[expose] public section


/-! A finite inverse moment makes the two logarithms and the two
information integrals well defined. Stationarity and calibration are
unnecessary for these assertions. -/

open Set Filter MeasureTheory ProbabilityTheory Finset
open scoped NNReal Classical
noncomputable section

namespace Random3SAT
open ThreeSat ThreeSat.Tree

variable {ν : Survey}
  (hi : Integrable (fun x : Message => (1-(x:ℝ))⁻¹) (ν : Measure Message))

namespace Direct

theorem abs_log_le {a b : ℝ} (hb : 0 < b) (hba : b ≤ a) (ha : a ≤ 1) :
    ‖Real.log a‖ ≤ b⁻¹ := by
  have hp := hb.trans_le hba
  rw [Real.norm_eq_abs,abs_of_nonpos (Real.log_nonpos hp.le ha), ← Real.log_inv]
  exact (Real.log_le_sub_one_of_pos (inv_pos.mpr hp)).trans
    ((sub_le_self _ zero_le_one).trans ((inv_le_inv₀ hp hb).mpr hba))

include hi

theorem first_finite {n : ℕ} (i : Fin n) :
    Integrable (fun x : Fin n → Message => (1-(x i:ℝ))⁻¹)
      (copies (ν : Measure Message) n) :=
  ((measurePreserving_eval (fun _ : Fin n => (ν : Measure Message)) i).integrable_comp
    hi.aestronglyMeasurable).mpr hi

theorem clause_finite : Integrable clauseLog (triples ν) := by
  have hm : Measurable clauseLog := by unfold clauseLog; fun_prop
  refine (first_finite hi (0 : Fin 3)).mono' hm.aestronglyMeasurable (ae_of_all _ fun x => ?_)
  refine abs_log_le (sub_pos.mpr (x 0).2.2) (sub_le_sub_left ?_ _)
    (sub_le_self _ (prod_nonneg fun i _ => (x i).2.1))
  rw [Fin.prod_univ_three]
  exact (mul_le_of_le_one_right (mul_nonneg (x 0).2.1 (x 1).2.1) (x 2).2.2.le).trans
    (mul_le_of_le_one_right (x 0).2.1 (x 1).2.2.le)

theorem warning_finite : Integrable (fun x : Message => (1-(x:ℝ))⁻¹) (warnings ν) := by
  have hp : Measurable pair := by unfold pair; fun_prop
  have hm : Measurable (fun x : Message => (1-(x:ℝ))⁻¹) := by fun_prop
  rw [warnings, integrable_map_measure hm.aestronglyMeasurable hp.aemeasurable]
  refine (first_finite hi (0 : Fin 2)).mono' (hm.comp hp).aestronglyMeasurable
    (ae_of_all _ fun x => ?_)
  have ha := sub_pos.mpr (pair x).2.2
  change ‖(1-(pair x:ℝ))⁻¹‖ ≤ _
  rw [Real.norm_eq_abs,abs_of_pos (inv_pos.mpr ha)]
  exact (inv_le_inv₀ ha (sub_pos.mpr (x 0).2.2)).mpr
    (sub_le_sub_left (mul_le_of_le_one_right (x 0).2.1 (x 1).2.2.le) _)

theorem sign_finite (a : ℝ≥0) : Integrable (fun u : Factor => (u:ℝ)⁻¹) (signs ν a) := by
  have h := Info.compound_mean (Mean.of_int (warning_finite hi)) a sign_meas
    (g:=fun u : Factor => (u:ℝ)⁻¹) (by fun_prop) (fun u => (inv_pos.mpr u.2.1).le)
    (by intro n v; rw [prod_inv_distrib]; rfl)
  exact h.integrable

theorem site_finite (r : ℝ) : Integrable siteLog (sides r ν) := by
  have hm : Measurable siteLog := by unfold siteLog z; fun_prop
  rw [sides_eq]
  refine ((sign_finite hi (rate r)).comp_fst _).mono' hm.aestronglyMeasurable
    (ae_of_all _ fun p => ?_)
  refine abs_log_le p.1.2.1 (a:=z p) ?_ ?_ <;> unfold z
  · linarith only [mul_le_of_le_one_left p.2.2.1.le p.1.2.2]
  · linarith only [mul_nonneg (sub_nonneg.mpr p.1.2.2) (sub_nonneg.mpr p.2.2.2)]

end Direct

include hi

theorem logarithms (r : ℝ) :
    Integrable siteLog (sides r ν) ∧
    Integrable clauseLog (Measure.pi (fun _ : Fin 3 => (ν : Measure Message))) :=
  ⟨Direct.site_finite hi r, Direct.clause_finite hi⟩

theorem zero_of_equation {r : ℝ} (he :
    (∫ p, siteLog p ∂sides r ν) =
    2*r*(∫ x, clauseLog x ∂Measure.pi (fun _ : Fin 3 => (ν : Measure Message)))) :
    Zero r ν :=
  ⟨(logarithms hi r).1,(logarithms hi r).2,he⟩

theorem information_integrable (r : ℝ) (ρ : Measure Observation) (hp : IsProbabilityMeasure ρ)
    (he : ρ.map Prod.fst = (ν : Measure Message)) :
    Integrable information (siteFailure r ρ) ∧ Integrable information (clauseFailure ρ) := by
  have hf : Integrable ThreeSat.Info.xGap ρ := by
    have hu : Integrable (fun t : Message => (1-t.val)⁻¹) (ρ.map Prod.fst) := he.symm ▸ hi
    exact hu.comp_measurable measurable_fst
  let E : ThreeSat.Info.Experiment := {law := ρ, prob := hp, finite := hf}
  exact ⟨(E.site (Direct.rate r)).gain_mean.integrable, E.clause.gain_mean.integrable⟩

end Random3SAT
