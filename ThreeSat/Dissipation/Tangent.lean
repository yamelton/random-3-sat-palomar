module
public import ThreeSat.Dissipation.Factor
import all ThreeSat.Dissipation.Factor
@[expose] public section


/-! Sum the first-sign deletion formula over the denominator
index and use the exact fixed point on the variable side. -/
open MeasureTheory Set Real Finset ThreeSat.Stability ThreeSat.Tree
open scoped NNReal Classical Topology
noncomputable section

namespace ThreeSat.Info


def impact (z : Point × Pair) := ent (X z.1) * U z.2 * (1-x z.1 * U z.2)⁻¹
def factorRatio (z : Point × Pair) := (1-(1-x z.1)*z.2.1.val)*(1-z.2.2.val)

theorem ratio_ok (z : Point × Pair) : factorRatio z ∈ Ico (0:ℝ) 1 := by
  have hh : 1-x z.1 ≤ 1 := sub_le_self _ (xr _).1
  unfold factorRatio
  refine ⟨mul_nonneg (sub_nonneg.mpr (mul_le_one₀ hh z.2.1.2.1.le z.2.1.2.2))
    (sub_nonneg.mpr z.2.2.2.2),?_⟩
  exact (mul_le_of_le_one_left (sub_nonneg.mpr z.2.2.2.2) (sub_le_self _
    (mul_nonneg (xp _).le z.2.1.2.1.le))).trans_lt (sub_lt_self _ z.2.2.2.1)

theorem kernel_eq (l : ℕ) (z : Point × Pair) : kernel l z =
    ent (X z.1) * (z.2.1.val*(1-z.2.2.val)) * factorRatio z ^ l := by
  rw [kernel,factorRatio,mul_pow,pow_succ]; ring

theorem kernel_nn (l : ℕ) (z : Point × Pair) : 0 ≤ kernel l z := by
  rw [kernel_eq]
  exact mul_nonneg (mul_nonneg (ent_bounds (Xr _)).1 (mul_nonneg z.2.1.2.1.le
    (sub_nonneg.mpr z.2.2.2.2))) (pow_nonneg (ratio_ok _).1 _)

theorem sum_kernel (z : Point × Pair) : HasSum (fun l => kernel l z) (impact z) := by
  have hh : 1-factorRatio z = Stability.norm z.2.1 z.2.2 * (1-x z.1 * U z.2) := by
    rw [U,root,mul_sub,mul_one,mul_left_comm,mul_div_cancel₀ _ (norm_pos z.2.1.2 z.2.2.2).ne']
    unfold Stability.norm factorRatio
    ring
  have he := (hasSum_geometric_of_lt_one (ratio_ok z).1 (ratio_ok z).2).mul_left
    (ent (X z.1) * (z.2.1.val*(1-z.2.2.val)))
  simp_rw [kernel_eq]
  rw [hh,mul_inv] at he
  convert he using 1
  rw [impact,U,root]
  ring

def localTerm (i : Index) (z : Point × Pair) :=
  coefficient i z.1 * U z.2^(i.2+1)

theorem sum_local (z : Point × Pair) :
    HasSum (fun i => localTerm i z) (impact z) := by
  have hh := mul_mem (xr z.1) (Ico_subset_Icc_self (legal z.2).first)
  have he := ent_sum (Xr z.1)
  have hu := hasSum_geometric_of_lt_one hh.1 hh.2
  have hs := he.mul hu (he.summable.mul_of_nonneg hu.summable
    (fee_nonneg (Xr _)) (fun _ => pow_nonneg hh.1 _))
  rw [impact,mul_right_comm]
  apply (hs.mul_right (U z.2)).congr_fun
  intro i
  rw [localTerm,coefficient,pow_succ,mul_pow]; ring

variable {P : Process} {E : Experiment}

theorem first_order (hp : E.prior = P.data.ν) (h : E.Calibrated) :
    HasSum (fun i : Index =>
      (P.rate:ℝ)*(weight i.1 * E.warning.deficit i.1 i.2 * E.b (i.2+1)))
      (E.field P.rate).linear := by
  let μ := E.warning.law.prod P.data.law
  have he := (E.field P.rate).linear_heat
  have hh : Mean μ (fun z => (P.rate:ℝ)*impact z) (E.field P.rate).linear := by
    rw [← he.tsum_eq]
    exact Mean.series (kernel_mean hp h) (fun _ _ => mul_nonneg P.rate.2 (kernel_nn _ _))
      (fun z => (sum_kernel z).mul_left _) he.summable
  have hi (i : Index) : Mean μ (fun z => (P.rate:ℝ)*localTerm i z)
      ((P.rate:ℝ)*(weight i.1 * E.warning.deficit i.1 i.2 * E.b (i.2+1))) := by
    rw [Experiment.b,hp]
    exact ((E.warning.remaining_mean i).prod ⟨P.data.int_u _,P.data.avg_u _⟩).scale _
  rw [← hh.eq]
  exact positive_sum hi (fun _ z => mul_nonneg P.rate.2 (mul_nonneg (coefficient_pos _ _)
    (pow_nonneg (legal z.2).first.1 _))) hh.integrable (fun z => (sum_local z).mul_left _)

end ThreeSat.Info

