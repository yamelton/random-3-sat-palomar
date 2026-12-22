module
public import ThreeSat.Dissipation.Deletion
import all ThreeSat.Dissipation.Deletion
@[expose] public section


/-! Separate the first sign. The posterior disappears from the
other factors by calibration. -/
open MeasureTheory Set Real Finset ThreeSat.Stability ThreeSat.Tree
open scoped NNReal Classical Topology
noncomputable section

namespace ThreeSat.Info


open Upper
variable {P : Process} {E : Experiment}

theorem first_mean (hp : E.prior = P.data.ν) (l : ℕ) :
    Mean P.data.μ (fun a => (1-a.val)^(l+1)) ((E.field P.rate).b (l+1)) := by
  rw [Experiment.b,Experiment.field_prior hp,moment,
    integral_map lack_meas.aemeasurable (Measurable.aestronglyMeasurable (by fun_prop))]
  exact Mean.of_int (int_pow (by fun_prop)
    (fun p => ⟨sub_nonneg.mpr p.2.2,sub_le_self _ p.2.1.le⟩) _)

theorem zeroth (hp : E.prior = P.data.ν) (l : ℕ) :
    Mean P.data.μ (fun a => a.val^l) (flip (E.field P.rate).c 0 l) := by
  have hh := (E.field P.rate).flip_mean 0 l
  let f (z : Msg) := (1-z.val)^l
  have hm : Measurable f := by unfold f; fun_prop
  have he : flip (E.field P.rate).c 0 l = ∫ x, f x ∂(E.field P.rate).prior := by
    rw [← hh.eq,Experiment.prior,integral_map measurable_fst.aemeasurable hm.aestronglyMeasurable]
    simp only [powerGap,pow_zero,one_mul,x,f]
  rw [he,Experiment.field_prior hp,integral_map lack_meas.aemeasurable hm.aestronglyMeasurable]
  simp only [f,lack,sub_sub_cancel]
  exact Mean.of_int (int_factor _ _)

def oneSide (l : ℕ) (z : Point × Factor) :=
  ent (X z.1) * z.2.val * (1-(1-x z.1)*z.2.val)^l

theorem one_mean (hp : E.prior = P.data.ν) (h : E.Calibrated) (l : ℕ) :
    Mean (E.warning.law.prod P.data.μ)
      (fun z => (P.rate:ℝ) * oneSide l z) ((E.field P.rate).heat l) := by
  have hh (j : ℕ) : Mean (E.warning.law.prod P.data.μ)
      (fun z => (P.rate:ℝ) * (cool j z.1 * z.2.val^(j+1)))
      (∫ p, cool j p ∂(E.field P.rate).law) := by
    rw [Experiment.field,E.warning.decrease _ _ (h.power 1)]
    exact ((Mean.of_int (bounded (cool_meas _) (cool_ok _))).prod (zeroth hp _)).scale _
  have hx (j : ℕ) : Mean (E.field P.rate).law (cool j)
      (∫ p, cool j p ∂(E.field P.rate).law) :=
    Mean.of_int (bounded (cool_meas _) (cool_ok _))
  have he : row l (fun j => ∫ p, cool j p ∂(E.field P.rate).law) = (E.field P.rate).heat l := by
    rw [← (mean_row hx l).eq,Experiment.heat]
    simp only [cool,row_mul,row_pow,sub_sub_cancel]
  refine (mean_row hh l).congr ?_ he
  intro z
  have hw (j : ℕ) : cool j z.1 * z.2.val^(j+1) =
      ent (X z.1) * z.2.val * ((1-x z.1)*z.2.val)^j := by
    rw [cool,mul_pow,pow_succ]; ring
  simp_rw [hw,row_mul,row_pow]
  rfl

def kernel (l : ℕ) (z : Point × Pair) :=
  ent (X z.1) * z.2.1.val * (1-(1-x z.1)*z.2.1.val)^l * (1-z.2.2.val)^(l+1)

theorem kernel_mean (hp : E.prior = P.data.ν) (h : E.Calibrated) (l : ℕ) :
    Mean (E.warning.law.prod P.data.law) (fun z => (P.rate:ℝ)*kernel l z)
      ((E.field P.rate).heat l * (E.field P.rate).c 1 l) := by
  rw [show (E.field P.rate).c 1 l = _ from ((h.power 1).sign P.rate) l]
  have hh := (one_mean hp h l).prod (first_mean hp l)
  have he : (E.warning.law.prod P.data.law).map MeasurableEquiv.prodAssoc.symm =
      (E.warning.law.prod P.data.μ).prod P.data.μ :=
    (measurePreserving_prodAssoc E.warning.law P.data.μ P.data.μ).symm.map_eq
  refine (mean_pull (MeasurableEquiv.measurable _) he hh).congr (fun z => ?_)
  change (P.rate:ℝ)*oneSide l (z.1,z.2.1)*(1-z.2.2.val)^(l+1) = _
  rw [kernel,oneSide,mul_assoc]

end ThreeSat.Info
