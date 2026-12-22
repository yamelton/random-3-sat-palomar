module
public import ThreeSat.Dissipation.Linear
import all ThreeSat.Dissipation.Linear
@[expose] public section


/-! The entropy weighted by the baseline can be evaluated by
distinguishing one factor of the Poisson product. -/
open MeasureTheory Set Real Finset ThreeSat.Stability ThreeSat.Tree
open scoped NNReal Classical Topology
noncomputable section

namespace ThreeSat.Info


def cool (l : ℕ) (p : Point) := ent (X p) * (1-x p)^l
def socket (l : ℕ) (z : Point × Point) := cool l z.1 * powerGap 1 l z.2

@[fun_prop] theorem cool_meas (l : ℕ) : Measurable (cool l) := by unfold cool; fun_prop
@[fun_prop] theorem socket_meas (l : ℕ) : Measurable (socket l) := by unfold socket; fun_prop

theorem cool_ok (l : ℕ) (p : Point) : |cool l p| ≤ 1 := by
  rw [cool,abs_of_nonneg (mul_nonneg (ent_bounds (Xr p)).1 (pow_nonneg (xp p).le _))]
  exact mul_le_one₀ (ent_bounds (Xr p)).2 (pow_nonneg (xp p).le _)
    (pow_le_one₀ (xp p).le (sub_le_self _ (xr p).1))

theorem socket_ok (l : ℕ) (z : Point × Point) : |socket l z| ≤ 1 := by
  rw [socket,abs_mul,abs_of_nonneg (powerGap_nonneg _ _ _)]
  refine mul_le_one₀ (cool_ok _ _) (powerGap_nonneg _ _ _) ?_
  rw [powerGap,pow_one]
  exact mul_le_one₀ (sub_le_self _ (Xr _).1) (pow_nonneg (xp _).le _)
    (pow_le_one₀ (xp _).le (sub_le_self _ (xr _).1))

theorem decompose (l n : ℕ) (u : Fin (n+1) → Point) :
    cool l (atLeastOne (n+1) u) = ∑ i, socket l (u i,atLeastOne n (fun j => u (i.succAbove j))) := by
  rw [cool,batch_ent,sum_mul,batch_x]
  apply sum_congr rfl
  intro i _
  rw [socket,cool,powerGap,pow_one,batch_x,i.prod_univ_succAbove,mul_pow]
  ring

namespace Experiment
variable (E : Experiment) (r : ℝ≥0)

theorem deletion (l : ℕ) :
    (∫ p, cool l p ∂(E.sign r).law) =
      (r:ℝ) * (∫ z, socket l z ∂E.law.prod (E.sign r).law) := by
  have he : ∀ u, cool l (atLeastOne 0 u) = 0 := by
    intro u; simp [cool,atLeastOne,ent,X]
  apply le_antisymm
  · exact poisson_delete E.law r atLeastOne_meas (cool_meas l) (socket_meas l)
      (cool_ok l) (socket_ok l) he (fun n u => (decompose _ _ _).le)
  have hn := poisson_delete E.law r atLeastOne_meas (f := fun p => -cool l p) (g := fun z => -socket l z) (cool_meas l).neg (socket_meas l).neg
    (by intro p; rw [abs_neg]; exact cool_ok l p) (by intro z; rw [abs_neg]; exact socket_ok l z)
    (by simp only [he,neg_zero,implies_true]) (by
      intro n u; rw [sum_neg_distrib,decompose])
  simp only [integral_neg,mul_neg,neg_le_neg_iff] at hn
  exact hn

theorem decrease (l : ℕ) (h : E.Calibrated) :
    (∫ p, cool l p ∂(E.sign r).law) =
    (r:ℝ) * ((∫ p, cool l p ∂E.law) * (flip (E.sign r).c 0 (l+1))) := by
  rw [deletion,← (h.sign r).powerGap_eq]
  exact congrArg ((r:ℝ) * ·) (((Mean.of_int (bounded (cool_meas l) (cool_ok l))).prod
    ((E.sign r).flip_mean 1 l)).eq)

end Experiment
end ThreeSat.Info

