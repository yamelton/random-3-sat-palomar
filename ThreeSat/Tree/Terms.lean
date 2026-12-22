module
public import ThreeSat.Tree.Contract
import all ThreeSat.Tree.Contract
@[expose] public section


/-! Control of the two linear terms and the joint term of the support recursion. -/

open MeasureTheory Set ThreeSat.Stability
noncomputable section

namespace ThreeSat.Tree.Branch
variable {P : Process} (L : Branch P)

theorem swap_strength (m : Siblings) : pairStrength m.swap = pairStrength m :=
  Subtype.ext (mul_comm _ _)

def kernel (P : Process) (x v : Msg) := v.val * P.H (strength (x,v))
def linear (P : Process) (m : Siblings) :=
  kernel P (childX m.1) (childX m.2) * prob m.1

@[fun_prop] theorem kernel_meas (x : Msg) : Measurable (kernel P x) := by
  unfold kernel
  fun_prop

theorem kernel_range (x v : Msg) : kernel P x v ∈ Icc (0:ℝ) 2 := by
  have hh := P.H_range (strength (x,v))
  exact ⟨mul_nonneg v.2.1 hh.1,(mul_le_of_le_one_left hh.1 v.2.2.le).trans hh.2⟩

@[fun_prop] theorem linear_meas : Measurable (linear P) := by
  unfold linear kernel
  fun_prop

theorem linear_range (m : Siblings) : linear P m ∈ Icc (0:ℝ) 2 := by
  have hh := kernel_range (P := P) (childX m.1) (childX m.2)
  exact ⟨mul_nonneg hh.1 (prob_nonneg _),
    (mul_le_of_le_one_right hh.1 (prob_range _).2).trans hh.2⟩

theorem kernel_j (x v : Msg) : kernel P x v = ∫ p, Data.pointJ x (v,p) ∂P.data.law := by
  rw [kernel,Process.H,← integral_const_mul]
  apply integral_congr_ae
  refine ae_of_all _ ?_
  intro p
  change v.val*(free (U p) (W p)/(1-W p*(x.val*v.val))*g (inc (U p) (W p) (x.val*v.val))) =
    v.val*free (U p) (W p)/(1-W p*(x.val*v.val))*g (inc (U p) (W p) (x.val*v.val))
  ring

theorem linear_at (x : Child) :
    2*P.rate * (∫ y, linear P (x,y) ∂L.law) ≤ P.ctrl.speed * weighted x := by
  obtain ⟨hi,hj⟩ := P.ctrl.J (value x) (value_range x)
  have he := mean_pull childX_meas L.survey
    (Mean.of_int (bounded' (μ := P.data.ν) (kernel_meas (P := P) (childX x)) (kernel_range _)))
  change 2*P.rate * (∫ y, kernel P (childX x) (childX y) * prob x ∂L.law) ≤ _
  rw [integral_mul_const,he.eq,← mul_assoc,weighted,← mul_assoc]
  simp_rw [kernel_j]
  rw [integral_prod _ hi] at hj
  exact mul_le_mul_of_nonneg_right hj (prob_nonneg _)

theorem linear_bound :
    2*P.rate * (∫ m, linear P m ∂L.pairLaw) ≤ P.ctrl.speed * L.G := by
  have hi := bounded' (μ := L.pairLaw) (linear_meas (P := P)) linear_range
  rw [integral_prod _ hi]
  exact ((Mean.of_int hi.integral_prod_left).scale _).mono (L.G_mean.scale P.ctrl.speed) L.linear_at

theorem reward_bound (m : Siblings) :
    reward P m ≤ linear P m + linear P m.swap + P.meanX*(weighted m.1 * prob m.2) := by
  have hh := P.H_upper (pairStrength m)
  have he : (pairStrength m:ℝ) ≤ value m.1 :=
    mul_le_of_le_one_right (value_range m.1).1 (value_range m.2).2.le
  have hx : 0 ≤ P.meanX := (by norm_num : (0:ℝ) ≤ 428/1000).trans P.meanX_bounds.1
  have hi := hh.trans (mul_le_mul_of_nonneg_right
    (g_mono he (Ico_subset_Icc_self (value_range m.1))) hx)
  have hd := mul_le_mul_of_nonneg_left hi (mul_nonneg (prob_nonneg m.1) (prob_nonneg m.2))
  change raw m * P.H (pairStrength m) ≤ value m.2 * P.H (pairStrength m)*prob m.1 +
    value m.1 * P.H (pairStrength m.swap)*prob m.2 + _
  rw [swap_strength,weighted,raw]
  linarith only [hd]

theorem upper :
    (1+P.rate*(2*P.meanX*L.D + L.D^2)/2)*L.step.G ≤ (P.ctrl.speed+P.rate*P.meanX*L.D)*L.G := by
  have hl := Mean.of_int (bounded' (μ := L.pairLaw) (linear_meas (P := P)) linear_range)
  have hr := Mean.of_int (bounded' (μ := L.pairLaw) (reward_meas (P := P)) reward_range)
  have he := hr.mono ((hl.add hl.swap).add ((L.G_mean.prod L.D_mean).scale P.meanX)) reward_bound
  refine L.one_step.trans ((mul_le_mul_of_nonneg_left he P.rate.2).trans ?_)
  have hb := L.linear_bound
  push_cast at hb
  change (P.rate:ℝ) * ((∫ m, linear P m ∂L.pairLaw) + (∫ m, linear P m ∂L.pairLaw) +
    P.meanX*(L.G*L.D)) ≤ _
  linarith only [hb]

end ThreeSat.Tree.Branch
