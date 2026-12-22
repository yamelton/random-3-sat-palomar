module
public import MeasurePort
public import ThreeSat.Info.Comparison
import all ThreeSat.Info.Comparison
@[expose] public section


/-! A conjunction of independent messages multiplies all mixed moments. -/

open MeasureTheory Set Real ThreeSat.Stability ThreeSat.Tree
noncomputable section

namespace ThreeSat.Info

def conjunction (t : Point × Point) : Point :=
  (strength (t.1.1,t.2.1),⟨X t.1 * X t.2,mul_nonneg (Xr _).1 (Xr _).1,
    mul_le_one₀ (Xr _).2 (Xr _).1 (Xr _).2⟩)

@[fun_prop] theorem conjunction_meas : Measurable conjunction := by
  apply Measurable.prodMk
  · fun_prop
  · apply Measurable.subtype_mk
    fun_prop

theorem conjunction_gap (t : Point × Point) : xGap (conjunction t) ≤ xGap t.1 :=
  Path.mul_gap t.1.1 t.2.1

theorem conjunction_mixed (n l : ℕ) (t : Point × Point) :
    mixed n l (conjunction t) = mixed n l t.1 * mixed n l t.2 := by
  change (X t.1*X t.2)^n * (x t.1*x t.2)^l = _
  rw [mul_pow,mul_pow]
  unfold mixed
  ring

namespace Experiment
variable (E D : Experiment)

def product : Experiment where
  law := (E.law.prod D.law).map conjunction
  prob := Measure.isProbabilityMeasure_map conjunction_meas.aemeasurable
  finite := by
    rw [integrable_map_measure xGap_meas.aestronglyMeasurable conjunction_meas.aemeasurable]
    exact ((Mean.of_int E.finite).fst D.law).integrable.mono'
      (xGap_meas.comp conjunction_meas).aestronglyMeasurable (ae_of_all _ fun t => by
        rw [Real.norm_eq_abs,Function.comp_apply,abs_of_nonneg (xg _).le]
        exact conjunction_gap _)

theorem product_prior : (E.product D).prior = (E.prior.prod D.prior).map strength := by
  unfold prior product
  dsimp only
  rw [Measure.map_map measurable_fst conjunction_meas,
    Measure.map_prod_map E.law D.law measurable_fst measurable_fst,
    Measure.map_map strength_meas (measurable_fst.prodMap measurable_fst)]
  rfl

theorem product_c (n l : ℕ) : (E.product D).c n l = E.c n l * D.c n l := by
  change (∫ p, mixed n l p ∂(E.law.prod D.law).map conjunction) = _
  rw [integral_map conjunction_meas.aemeasurable (mixed_meas n l).aestronglyMeasurable]
  simp_rw [conjunction_mixed]
  exact ((E.c_mean n l).prod (D.c_mean n l)).eq

theorem product_b (l : ℕ) : (E.product D).b l = E.b l * D.b l := by
  rw [← c_zero,product_c,c_zero,c_zero]

theorem Calibrated.mul {E D : Experiment} (h : E.Calibrated) (k : D.Calibrated) :
    (E.product D).Calibrated := by
  intro l
  rw [product_b,product_c,h,k]

def power : ℕ → Experiment
  | 0 => E
  | n+1 => (power n).product E

theorem power_c (d n l : ℕ) : (E.power d).c n l = E.c n l ^ (d+1) := by
  induction d with
  | zero => simp [power]
  | succ d ih => rw [power,product_c,ih,pow_succ _ (d+1)]

theorem power_b (d l : ℕ) : (E.power d).b l = E.b l ^ (d+1) := by
  rw [← c_zero,power_c,c_zero]

theorem Calibrated.power {E : Experiment} (h : E.Calibrated) (d : ℕ) :
    (E.power d).Calibrated := by
  intro l
  rw [power_c,power_b,h]

def warning := E.power 1
def clause := E.power 2

theorem warning_prior : E.warning.prior = (E.prior.prod E.prior).map strength :=
  E.product_prior E

theorem warning_c (n l : ℕ) : E.warning.c n l = E.c n l ^ 2 := E.power_c 1 n l
theorem clause_c (n l : ℕ) : E.clause.c n l = E.c n l ^ 3 := E.power_c 2 n l
theorem clause_b (l : ℕ) : E.clause.b l = E.b l ^ 3 := E.power_b 2 l

end Experiment
end ThreeSat.Info
