module
public import ThreeSat.Dissipation.Tangent
import all ThreeSat.Dissipation.Tangent
@[expose] public section


/-! A sum of squares in ordinary integer moments. Both sums on
the right are absolutely convergent and nonnegative. -/
open MeasureTheory Set Real Finset ThreeSat.Stability ThreeSat.Tree
open scoped NNReal Classical Topology
noncomputable section

namespace ThreeSat.Info


def price (b c : ℝ) := (b-c)^2 * (b+2*c)/3

theorem price_bound {b c : ℝ} (hb : 0 ≤ b) (hc : 0 ≤ c) (hu : c ≤ b) :
    (b^2-c^2)^2 ≤ 4*b*price b c := by
  have he : 4*b*price b c - (b^2-c^2)^2 = (b-c)^3*(b+3*c)/3 := by unfold price; ring
  apply sub_nonneg.mp
  rw [he]
  have := sub_nonneg.mpr hu
  positivity

namespace Experiment
variable (E : Experiment)

def bill (i : Index) := weight i.1 * price (E.b (i.2+1)) (E.c (i.1+2) i.2)
def cost := ∑' i, E.bill i

theorem bill_nn (i : Index) : 0 ≤ E.bill i :=
  mul_nonneg (weight_pos _).le (div_nonneg (mul_nonneg (sq_nonneg _)
    (add_nonneg (moment_nonneg _ _) (mul_nonneg (by norm_num) (E.c_range _ _).1))) (by norm_num))

variable {r : ℝ} {P : Process} {E}

theorem bill_sum (h : E.Calibrated) : HasSum E.bill E.cost := by
  refine Summable.hasSum (E.deficit_sum.summable.of_nonneg_of_le E.bill_nn (fun i => ?_))
  have hb := E.c_range 1 i.2
  rw [h] at hb
  have hd := E.deficit_nn i.1 i.2
  have hh := (E.deficit_le i.1 i.2).trans (E.c_range _ _).2
  have hu := (E.c_range (i.1+2) i.2).2
  refine mul_le_mul_of_nonneg_left ?_ (weight_pos _).le
  change price _ _ ≤ _
  rw [price,← h,← deficit,mul_div_assoc]
  refine (mul_le_of_le_one_right (sq_nonneg _) ?_).trans ?_
  · rw [h]; linarith only [hb.2,hu]
  rw [sq]
  exact mul_le_of_le_one_right hd hh

theorem linear_identity (h : E.Calibrated) (hp : E.prior = P.data.ν)
    (hr : (P.rate:ℝ) = 3*r/2) :
    2*(E.field P.rate).linear - 2*r*E.clause.loss = 2*(P.rate:ℝ)*E.cost := by
  have hs := ((first_order hp h).mul_left 2).sub (E.clause.loss_series.mul_left (2*r))
  refine hs.unique (((bill_sum h).mul_left (2*(P.rate:ℝ))).congr_fun ?_)
  intro i
  simp only [remaining,bill,price,deficit,warning_c,clause_c,h i.2,hr]
  ring

theorem identity (h : E.Calibrated) (hp : E.prior = P.data.ν)
    (hr : (P.rate:ℝ) = 3*r/2) :
    E.difference P.rate r = (E.field P.rate).square - 2*(P.rate:ℝ)*E.cost := by
  rw [difference,site,product_loss,← linear_identity h hp hr]
  ring

theorem true_price (h : E.Calibrated) (i l : ℕ) :
    E.warning.deficit i l ^ 2 ≤ 4 * E.b (l+1) * price (E.b (l+1)) (E.c (i+2) l) := by
  rw [deficit,warning_c,warning_c,h]
  exact price_bound (moment_nonneg _ _) (E.c_range _ _).1 ((E.c_upper _ _).trans_eq (h _))

end Experiment
end ThreeSat.Info
