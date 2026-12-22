module
public import ThreeSat.Tree.Weight
import all ThreeSat.Tree.Weight
@[expose] public section


open MeasureTheory Set ThreeSat.Stability
noncomputable section

namespace ThreeSat.Tree

variable {Ω Γ : Type*} [MeasurableSpace Ω] [MeasurableSpace Γ] {μ : Measure Ω}

theorem mean_range [IsProbabilityMeasure μ] {f : Ω → ℝ} (hf : Measurable f)
    {b : ℝ} (hb : ∀ x, f x ∈ Icc (0:ℝ) b) :
    (∫ x, f x ∂μ) ∈ Icc (0:ℝ) b := by
  have he := Mean.of_int (bounded' (μ := μ) hf hb)
  exact ⟨he.nonneg (fun x => (hb x).1),he.mono (Mean.const _ _) (fun x => (hb x).2)⟩

theorem mean_pull {ν : Measure Γ} {f : Ω → Γ} {g : Γ → ℝ}
    (hf : Measurable f) (hν : μ.map f = ν) {a : ℝ} (h : Mean ν g a) :
    Mean μ (fun x => g (f x)) a := by
  subst ν
  exact ⟨(integrable_map_measure h.integrable.aestronglyMeasurable hf.aemeasurable).mp h.integrable,
    (integral_map hf.aemeasurable h.integrable.aestronglyMeasurable).symm.trans h.eq⟩

def weighted (x : Child) := g (value x) * prob x

@[fun_prop] theorem weighted_meas : Measurable weighted := by unfold weighted g; fun_prop

theorem weighted_range (x : Child) : weighted x ∈ Icc (0:ℝ) 2 := by
  have hg := g_bounds (Ico_subset_Icc_self (value_range x))
  exact ⟨mul_nonneg (zero_le_one.trans hg.1) (prob_nonneg x),
    (mul_le_of_le_one_right (zero_le_one.trans hg.1) (prob_range x).2).trans hg.2⟩

theorem prob_le_weight (x : Child) : prob x ≤ weighted x :=
  le_mul_of_one_le_left (prob_nonneg _) (g_bounds (Ico_subset_Icc_self (value_range x))).1

namespace Process
variable (P : Process)

def meanX := moment P.data.ν 1

theorem meanX_bounds : meanX P ∈ Icc (428/1000:ℝ) (430/1000) :=
  ⟨P.stable.1.1.le, P.stable.1.2.le⟩

theorem avg_le : avg P.data.μ ≤ P.meanX := P.field_mean

def K (y : Factor) := ∫ x, weight (x,y) ∂P.data.μ
def H (x : Msg) := ∫ p, response p x ∂P.data.law

@[fun_prop] theorem K_meas : Measurable P.K :=
  weight_meas.stronglyMeasurable.integral_prod_left'.measurable

@[fun_prop] theorem H_meas : Measurable P.H :=
  response_meas.stronglyMeasurable.integral_prod_left'.measurable

theorem K_range (y : Factor) : P.K y ∈ Icc (0:ℝ) 2 :=
  mean_range (μ := P.data.μ) (f := fun x => weight (x,y)) (weight_meas.comp (measurable_id.prodMk measurable_const)) (fun _ => weight_range _)

theorem response_at (x : Msg) : Measurable (fun p : Pair => response p x) := by
  unfold response g inc free
  fun_prop

theorem H_range (x : Msg) : P.H x ∈ Icc (0:ℝ) 2 :=
  mean_range (μ := P.data.law) (f := fun p => response p x) (response_at x)
    (fun p => response_range p x)

theorem H_upper (x : Msg) : P.H x ≤ g x * P.meanX := by
  have hx := Ico_subset_Icc_self x.property
  have hr := Mean.of_int (bounded' (μ := P.data.law) (g := fun p => response p x)
    (response_at x) (fun p => response_range p x))
  have hr' := hr.scale (1-a*x)
  have he := hr'.mono (((P.data.mean_field.fst P.data.μ).scale (1-slope x)).add
    ((P.data.mean_field.snd P.data.μ).scale (slope x))) (fun p => response_upper p x)
  have ha := sub_pos.mpr (mul_mem ⟨a_pos.le,a_lt_one⟩ hx).2
  rw [g, div_mul_eq_mul_div,one_mul,le_div_iff₀ ha,H]
  linarith only [he,P.avg_le]

theorem K_add (m : Siblings) (y : Factor) : (marks.gap m:ℝ) * P.K y ≤
    P.K (combine (marks.gap m) y) := by
  have he (z : Factor) := Mean.of_int (bounded' (μ := P.data.μ)
    (g := fun x => weight (x,z)) (weight_meas.comp (measurable_id.prodMk measurable_const))
    (fun _ => weight_range _))
  apply ((he y).scale _).mono (he _)
  intro x
  change (1-(pairStrength m:ℝ)) * weight (x,y) ≤ weight (inserted (x,y) (pairStrength m))
  rw [weight_insert]
  exact mul_le_mul_of_nonneg_left (response_lower _ _) (sub_nonneg.mpr (pairStrength m).2.2.le)

end Process

namespace Branch
variable {P : Process} (L : Branch P)

def D := ∫ x, prob x ∂L.law
def G := ∫ x, weighted x ∂L.law

theorem X_mean : Mean L.law value P.meanX := by
  have h := mean_pull childX_meas L.survey (P.data.means_v 1)
  simpa only [pow_one] using! h

theorem D_mean : Mean L.law prob L.D := Mean.of_int (bounded' prob_meas prob_range)
theorem G_mean : Mean L.law weighted L.G := Mean.of_int (bounded' weighted_meas weighted_range)

theorem D_range : L.D ∈ Icc (0:ℝ) 1 := mean_range prob_meas prob_range
theorem G_range : L.G ∈ Icc (0:ℝ) 2 := mean_range weighted_meas weighted_range
theorem D_le_G : L.D ≤ L.G := L.D_mean.mono L.G_mean prob_le_weight

theorem intensity : (∫ x, marks.intensity x ∂L.pairLaw) = 2*P.meanX*L.D + L.D^2 := by
  simp_rw [marks_intensity]
  have h := ((L.X_mean.prod L.D_mean).add (L.X_mean.prod L.D_mean).swap).add
    (L.D_mean.prod L.D_mean)
  simpa only [show P.meanX*L.D + P.meanX*L.D + L.D*L.D = 2*P.meanX*L.D + L.D^2 by ring]
    using! h.eq

end Branch
end ThreeSat.Tree
