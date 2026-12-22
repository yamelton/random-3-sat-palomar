module
public import ThreeSat.Blind.Diagonal
import all ThreeSat.Blind.Diagonal
@[expose] public section


/-! A pair of ordinary generating variables for the mixed moments. -/
open MeasureTheory Set Real Finset Filter ThreeSat.Stability ThreeSat.Info
open scoped NNReal Classical Topology
noncomputable section

namespace ThreeSat.Blind

open ThreeSat.Tree ThreeSat.Thin ThreeSat.Extremum


def probe (t p : ℝ) (z : Point) := X z ^ 2 / (1-t*X z) / (1-p*x z)
def read (E : Experiment) (t p : ℝ) := ∫ z, probe t p z ∂E.law
def incTest (E : Experiment) (t p : ℝ) := read E t p - read (diag E) t p

@[fun_prop] theorem probe_m (t p : ℝ) : Measurable (probe t p) := by
  unfold probe; fun_prop

theorem denom {t u : ℝ} (ht : t ∈ Ico (0:ℝ) 1) (hu : u ∈ Icc (0:ℝ) 1) :
    0 < 1-t*u := sub_pos.mpr (Stability.mul_mem ht hu).2

variable {E : Experiment} {t p : ℝ} (ht : t ∈ Ico (0:ℝ) 1) (hp : p ∈ Ico (0:ℝ) 1)

def ceiling (t p : ℝ) := (1-t)⁻¹*(1-p)⁻¹
theorem probe_first (ht : t ∈ Ico (0:ℝ) 1) (z : Point) :
    X z ^ 2 / (1-t*X z) ≤ (1-t)⁻¹ := by
  rw [← one_div]
  exact div_le_div₀ zero_le_one (pow_le_one₀ (Xr z).1 (Xr z).2)
    (sub_pos.mpr ht.2) (sub_le_sub_left (mul_le_of_le_one_right ht.1 (Xr z).2) 1)

include ht hp

theorem probe_ok (z : Point) : probe t p z ∈ Icc (0:ℝ) (ceiling t p) := by
  have he := denom hp (Ico_subset_Icc_self (xr z))
  refine ⟨div_nonneg (div_nonneg (sq_nonneg _) (denom ht (Xr z)).le) he.le,?_⟩
  rw [ceiling,← div_eq_mul_inv]
  exact div_le_div₀ (inv_nonneg.mpr (sub_nonneg.mpr ht.2.le)) (probe_first ht z)
    (sub_pos.mpr hp.2) (sub_le_sub_left (mul_le_of_le_one_right hp.1 (xr z).2.le) 1)

theorem read_mean (E : Experiment) : Mean E.law (probe t p) (read E t p) :=
  Mean.of_int (bounded' (probe_m _ _) (probe_ok ht hp))

theorem inc_upper (E : Experiment) :
    incTest E t p ≤ (1-t)⁻¹*(∫ z, xGap z ∂E.law) := by
  refine (sub_le_self _ ((read_mean ht hp (diag E)).nonneg fun z =>
    (probe_ok ht hp z).1)).trans ?_
  apply (read_mean ht hp E).mono ((Mean.of_int E.finite).scale _)
  intro z
  rw [probe,div_eq_mul_inv _ (1-p*_)]
  exact mul_le_mul (probe_first ht z)
    (one_div_le_one_div_of_le (xp z)
      (sub_le_sub_left (mul_le_of_le_one_left (xr z).1 hp.2.le) 1)
      |>.trans_eq (by rw [one_div]; rfl) |>.trans' (one_div _).symm.le)
    (inv_nonneg.mpr (denom hp (Ico_subset_Icc_self (xr _))).le)
    (inv_nonneg.mpr (sub_nonneg.mpr ht.2.le))

theorem read_eq (E : Experiment) :
    HasSum (fun m : Index => E.c (m.1+2) m.2 * (t^m.1 * p^m.2)) (read E t p) := by
  refine positive_sum (fun m : Index => (E.c_mean (m.1+2) m.2).mul (t^m.1*p^m.2))
    (fun m z => mul_nonneg (mixed_range _ _ z).1
      (mul_nonneg (pow_nonneg ht.1 _) (pow_nonneg hp.1 _)))
    (read_mean ht hp E).integrable ?_
  intro z
  have hx := Stability.mul_mem ht (Xr z)
  have hy := Stability.mul_mem hp (Ico_subset_Icc_self (xr z))
  have hs := hasSum_geometric_of_lt_one hx.1 hx.2
  have hu := hasSum_geometric_of_lt_one hy.1 hy.2
  rw [probe,div_eq_mul_inv,div_eq_mul_inv,mul_assoc]
  apply ((hs.mul hu (hs.summable.mul_of_nonneg hu.summable (fun _ => pow_nonneg hx.1 _)
    (fun _ => pow_nonneg hy.1 _))).mul_left _).congr_fun
  intro m
  rw [Info.mixed,pow_add,mul_pow,mul_pow]
  ring

theorem inc_nonneg (h : E.Calibrated) : 0 ≤ incTest E t p := by
  refine sub_nonneg.mpr (hasSum_le ?_ (read_eq ht hp _) (read_eq ht hp _))
  intro m
  rw [diag_c]
  exact mul_le_mul_of_nonneg_right (E.c_lower h (m.1+1) m.2)
    (mul_nonneg (pow_nonneg ht.1 _) (pow_nonneg hp.1 _))

omit ht hp in
theorem inc_zero (E : Experiment) : incTest E 0 0 = E.explained := by
  have he (D : Experiment) : read D 0 0 = D.c 2 0 := by
    simp [read,probe,Experiment.c,Info.mixed]
  rw [incTest,he,he,diag_c]
  rfl

end ThreeSat.Blind
