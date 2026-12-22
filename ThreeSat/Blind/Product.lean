module
public import ThreeSat.Blind.Function
import all ThreeSat.Blind.Function
@[expose] public section


/-! Generating the product of two messages gives a single distinguished
coordinate, with the other one drawn from the arithmetic mean. -/
open MeasureTheory Set Real Finset Filter ThreeSat.Stability ThreeSat.Info
open scoped NNReal Classical Topology
noncomputable section

namespace ThreeSat.Blind

open ThreeSat.Tree ThreeSat.Thin ThreeSat.Extremum


variable {E D : Experiment} {t p : ℝ} (ht : t ∈ Ico (0:ℝ) 1) (hp : p ∈ Ico (0:ℝ) 1)

theorem scale_ok (ht : t ∈ Ico (0:ℝ) 1) (z : Point) :
    t*X z ∈ Ico (0:ℝ) 1 := Stability.mul_mem ht (Xr z)
theorem prior_ok (hp : p ∈ Ico (0:ℝ) 1) (z : Point) :
    p*x z ∈ Ico (0:ℝ) 1 := Stability.mul_mem hp (Ico_subset_Icc_self (xr z))

theorem probe_prod (t p : ℝ) (z w : Point) :
    probe t p (Info.conjunction (z,w)) = X z ^ 2 * probe (t*X z) (p*x z) w := by
  change (X z * X w)^2 / (1-t*(X z*X w)) / (1-p*(x z*x w)) = _
  rw [probe,mul_pow,← mul_assoc,← mul_assoc]
  ring

@[fun_prop] theorem read_m (D : Experiment) : Measurable (fun u : ℝ × ℝ => read D u.1 u.2) := by
  have hm : Measurable (fun z : Point × (ℝ × ℝ) => probe z.2.1 z.2.2 z.1) := by
    unfold probe; fun_prop
  exact (hm.stronglyMeasurable.integral_prod_left' (μ := D.law)).measurable

@[fun_prop] theorem inc_m (D : Experiment) : Measurable (fun u : ℝ × ℝ => incTest D u.1 u.2) :=
  (read_m D).sub (read_m (diag D))

include ht hp

theorem product_mean (E D : Experiment) :
    Mean E.law (fun z => X z ^ 2 * read D (t*X z) (p*x z)) (read (E.product D) t p) := by
  have hh : Mean (E.law.prod D.law) (fun u => probe t p (Info.conjunction u))
      (read (E.product D) t p) :=
    mean_pull conjunction_meas (show (E.law.prod D.law).map Info.conjunction =
      (E.product D).law from rfl) (read_mean ht hp _)
  have he (z : Point) :
      (∫ w, probe t p (Info.conjunction (z,w)) ∂D.law) =
      X z ^ 2 * read D (t*X z) (p*x z) := by
    simp_rw [probe_prod,integral_const_mul,read]
  have hi := hh.integrable.integral_prod_left
  have hw := (integral_prod _ hh.integrable).symm.trans hh.eq
  simp_rw [he] at hi hw
  exact ⟨hi,hw⟩

omit ht hp in
theorem product_comm (E D : Experiment) : read (E.product D) t p = read (D.product E) t p := by
  have he : E.product D = D.product E := by
    apply experiment_ext
    funext i j
    rw [Experiment.product_c,Experiment.product_c,mul_comm]
  rw [he]

theorem half_mean (E D : Experiment) :
    Mean (half E (diag E)).law (fun z => X z ^ 2 * incTest D (t*X z) (p*x z))
      (read ((half E (diag E)).product D) t p -
        read ((half E (diag E)).product (diag D)) t p) :=
  ((product_mean ht hp _ D).sub (product_mean ht hp _ (diag D))).congr
    fun _ => (mul_sub _ _ _).symm

theorem warning_read (E : Experiment) :
    incTest E.warning t p =
      2 * ∫ z, X z ^ 2 * incTest E (t*X z) (p*x z) ∂(half E (diag E)).law := by
  have he (D : Experiment) :
      read ((half E (diag E)).product D) t p =
        (read (E.product D) t p + read ((diag E).product D) t p)/2 := by
    rw [← (product_mean ht hp _ _).eq,half_int (product_mean ht hp _ _).integrable
      (product_mean ht hp _ _).integrable,(product_mean ht hp _ _).eq,(product_mean ht hp _ _).eq]
  rw [(half_mean ht hp _ _).eq,he,he,product_comm (t := t) (p := p) (diag E) E,
    incTest,← diag_warning]
  change read (E.product E) t p - read ((diag E).product (diag E)) t p = _
  ring

end ThreeSat.Blind
