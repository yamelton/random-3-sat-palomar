module
public import ThreeSat.Extremum.Update
import all ThreeSat.Extremum.Update
@[expose] public section


/-! The transpose of the averaging kernel is precisely the posterior
update on deficits. No bound on a number of moments is used. -/
open MeasureTheory Set Real Finset Filter ThreeSat.Stability ThreeSat.Info
open scoped NNReal Classical Topology
noncomputable section

namespace ThreeSat.Extremum

open ThreeSat.Tree ThreeSat.Thin


def left (z : Duo) (j i : ℕ) :=
  weight i * Thin.C (post z.1) i j * (X z.2-X z.2^(i+2))
def right (z : Duo) (k l : ℕ) := Thin.B (pre z.1) l k * x z.2^l

theorem left_nn (z : Duo) (j i : ℕ) : 0 ≤ left z j i :=
  mul_nonneg (mul_nonneg (weight_pos _).le (B_nn (post_ok _) _ _))
    (sub_nonneg.mpr (by simpa using pow_le_pow_of_le_one (Xr z.2).1 (Xr z.2).2 (show 1 ≤ i+2 by omega)))

theorem right_nn (z : Duo) (k l : ℕ) : 0 ≤ right z k l :=
  mul_nonneg (B_nn (Ioc_subset_Icc_self (pre_ok _)) _ _) (pow_nonneg (xr _).1 _)

theorem left_sum (z : Duo) (j : ℕ) :
    HasSum (left z j) (weight j * (post z.1*X z.2 - Z z * y z ^ (j+2))) := by
  have hn := post_ok z.1
  rcases hn.1.eq_or_lt with hz|hz
  · have he (i : ℕ) : left z j i = 0 := by
      rw [left,balance,← hz]; ring
    rw [show left z j = fun _ => 0 from funext he]
    simp only [y,← hz,zero_mul,zero_div,zero_pow (show j+2 ≠ 0 by omega),mul_zero,sub_zero]
    exact hasSum_zero
  have he : 1 - (1-post z.1) * X z.2 = Z z := by rw [post,sub_sub_cancel]; rfl
  have hs := (B_series ⟨hz,hn.2⟩ (Xr z.2) j).mul_left (post z.1^2 * weight j * X z.2^2)
  rw [he] at hs
  have hf := ((C_column hn j).mul_right (X z.2)).sub hs
  convert hf.congr_fun (g := left z j) (by
    intro i; rw [left,balance,pow_add]; ring) using 1
  have hp : 0 < Z z := by
    rw [← he]
    exact sub_pos.mpr ((mul_le_of_le_one_right (sub_nonneg.mpr hn.2)
      (Xr z.2).2).trans_lt (sub_lt_self _ hz))
  rw [y,div_pow,pow_add (post _ * _) j 2,pow_succ _ (j+1)]
  field_simp [hp.ne']

theorem right_sum (z : Duo) (k : ℕ) : HasSum (right z k) (baseU z ^ k / z0 z) := by
  have hs := B_series (pre_ok z.1) (Ico_subset_Icc_self (xr z.2)) k
  rw [show 1-(1-pre z.1)*x z.2 = z0 z by rw [pre,sub_sub_cancel,z0_eq],
    pow_succ,div_mul_eq_div_div,← div_pow,← baseU_eq] at hs
  exact hs

def coef (m n : Index) (p : Point) :=
  Thin.C (post p) m.1 n.1 * Thin.B (pre p) m.2 n.2
def matrix (E : Experiment) (m n : Index) := ∫ p, coef m n p ∂E.law

theorem coef_nn (m n : Index) (p : Point) : 0 ≤ coef m n p :=
  mul_nonneg (B_nn (post_ok _) _ _) (B_nn (Ioc_subset_Icc_self (pre_ok _)) _ _)
theorem coef_mean (E : Experiment) (m n : Index) : Mean E.law (coef m n) (matrix E m n) := by
  apply Mean.of_int
  apply bounded' (by unfold coef Thin.C Thin.B; fun_prop)
  exact fun p => ⟨coef_nn _ _ p,mul_le_one₀ (B_bound (post_ok _) _ _)
    (B_nn (Ioc_subset_Icc_self (pre_ok _)) _ _) (B_bound (Ioc_subset_Icc_self (pre_ok _)) _ _)⟩

theorem matrix_nn (E : Experiment) (m n : Index) : 0 ≤ matrix E m n :=
  (coef_mean E m n).nonneg (coef_nn _ _)

theorem entry_mean (E : Experiment) (m n : Index) :
    Mean (E.law.prod E.law) (fun z => left z n.1 m.1 * right z n.2 m.2)
      (matrix E m n * E.remaining m) := by
  refine ((coef_mean E m n).prod (E.remaining_mean m)).congr ?_
  intro z
  unfold left right coef coefficient fee
  ring

theorem column {E : Experiment} {P : Process} (h : E.Calibrated) (hp : E.prior = P.data.μ.map lack)
    (n : Index) :
    HasSum (fun m => matrix E m n * E.remaining m) ((update h hp).remaining n) := by
  have hv := (update_deficit h hp n.1 n.2).scale (weight n.1)
  change HasSum _ (weight n.1 * (update h hp).deficit n.1 n.2)
  rw [← hv.eq]
  refine positive_sum (fun m => entry_mean E m n)
    (fun m z => mul_nonneg (left_nn z _ _) (right_nn z _ _)) hv.integrable ?_
  intro z
  have hl := left_sum z n.1
  have hr := right_sum z n.2
  rw [← mul_assoc]
  exact hl.mul hr (hl.summable.mul_of_nonneg hr.summable (left_nn z _) (right_nn z _))

end ThreeSat.Extremum
