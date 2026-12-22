module
public import ThreeSat.Info.Endpoints
import all ThreeSat.Info.Endpoints
@[expose] public section


/-! A real factorization of the information functional. Write
  D(n,l) = E[(X-X^n) x^l].
The loss of a product of two copies splits into a linear term and
minus the squared norm of D. -/
open MeasureTheory Set Real Finset ThreeSat.Stability ThreeSat.Tree
open scoped NNReal Classical Topology
noncomputable section

namespace ThreeSat.Info


@[fun_prop] theorem ent_meas : Measurable ent := by unfold ent; fun_prop

theorem ent_prod {ι : Type} [DecidableEq ι] (s : Finset ι) (v : ι → ℝ) :
    ent (1-∏ i ∈ s, v i) = ∑ i ∈ s, ent (1-v i) * ∏ j ∈ s.erase i, v j := by
  have he (x y : ℝ) : ent (1-x*y) = ent (1-x)*y+x*ent (1-y) := by
    by_cases hx : x = 0
    · simp [hx,ent]
    by_cases hy : y = 0
    · simp [hy,ent]
    simp only [ent,sub_sub_cancel,log_mul hx hy]
    ring
  induction s using Finset.induction_on with
  | empty => simp [ent]
  | @insert i s hi ih =>
    rw [prod_insert hi,he,ih,sum_insert hi,erase_insert hi,mul_sum]
    congr 1
    apply sum_congr rfl
    intro j hj
    rw [erase_insert_of_ne (ne_of_mem_of_not_mem hj hi).symm,prod_insert (by simp [hi])]
    ring

theorem batch_ent (n : ℕ) (u : Fin (n+1) → Point) :
    ent (X (atLeastOne (n+1) u)) = ∑ i, ent (X (u i)) *
      (1-X (atLeastOne n (fun j => u (i.succAbove j)))) := by
  rw [← sub_sub_cancel 1 (X _),batch_X,ent_prod]
  apply sum_congr rfl
  intro i _
  rw [sub_sub_cancel,batch_X]
  congr 1
  let f (j : Fin (n+1)) := if j = i then 1 else 1-X (u j)
  have he : (∏ j ∈ univ.erase i, (1-X (u j))) = ∏ j, f j := by
    rw [← prod_erase_mul _ f (mem_univ i),show f i = 1 by simp [f],mul_one]
    exact prod_congr rfl fun j hj => (if_neg (mem_erase.mp hj).1).symm
  refine he.trans ?_
  rw [i.prod_univ_succAbove]
  simp [f]

namespace Experiment
variable (E : Experiment)

def deficit (i l : ℕ) := E.c 1 l - E.c (i+2) l
def heat (l : ℕ) := ∫ p, ent (X p) * x p^l ∂E.law

theorem deficit_nn (i l : ℕ) : 0 ≤ E.deficit i l := sub_nonneg.mpr (E.c_upper (i+1) l)
theorem deficit_le (i l : ℕ) : E.deficit i l ≤ E.c 1 l :=
  sub_le_self _ (E.c_range _ _).1

theorem heat_mean (l : ℕ) : Mean E.law (fun p => ent (X p) * x p^l) (E.heat l) := by
  apply Mean.of_int
  exact bounded' (by fun_prop) fun p =>
    ⟨mul_nonneg (ent_bounds (Xr p)).1 (pow_nonneg (xr p).1 _),
      mul_le_one₀ (ent_bounds (Xr p)).2 (pow_nonneg (xr p).1 _)
        (pow_le_one₀ (xr p).1 (xr p).2.le)⟩

theorem heat_series (l : ℕ) :
    HasSum (fun i => weight i * E.deficit i l) (E.heat l) :=
  positive_sum (f := fun i => coefficient (i,l)) (fun i => E.remaining_mean (i,l))
    (fun _ => coefficient_pos _) (E.heat_mean l).integrable
      (fun p => (ent_sum (Xr p)).mul_right _)

theorem deficit_sum : HasSum (fun z : Index => weight z.1 * E.deficit z.1 z.2) E.loss :=
  E.loss_series

def square := ∑' z : Index, weight z.1 * E.deficit z.1 z.2 ^ 2
def linear := ∑' z : Index, weight z.1 * E.deficit z.1 z.2 * E.c 1 z.2

theorem square_sum : HasSum (fun z : Index => weight z.1 * E.deficit z.1 z.2 ^ 2) E.square := by
  refine Summable.hasSum (E.deficit_sum.summable.of_nonneg_of_le
    (fun z => mul_nonneg (weight_pos _).le (sq_nonneg _)) (fun z => ?_))
  rw [sq]
  exact mul_le_mul_of_nonneg_left (mul_le_of_le_one_right (E.deficit_nn _ _)
    ((E.deficit_le _ _).trans (E.c_range _ _).2)) (weight_pos _).le

theorem linear_sum :
    HasSum (fun z : Index => weight z.1 * E.deficit z.1 z.2 * E.c 1 z.2) E.linear :=
  Summable.hasSum (E.deficit_sum.summable.of_nonneg_of_le
    (fun _ => mul_nonneg (mul_nonneg (weight_pos _).le (E.deficit_nn _ _)) (E.c_range _ _).1)
    (fun _ => mul_le_of_le_one_right (mul_nonneg (weight_pos _).le (E.deficit_nn _ _))
      (E.c_range _ _).2))

theorem linear_heat : HasSum (fun l => E.heat l * E.c 1 l) E.linear :=
  ((Equiv.prodComm _ _).hasSum_iff.mpr E.linear_sum).prod_fiberwise
    (fun l => (E.heat_series l).mul_right _)

theorem product_loss : (E.product E).loss = 2*E.linear - E.square := by
  refine (E.product E).loss_series.unique (((E.linear_sum.mul_left 2).sub E.square_sum).congr_fun ?_)
  intro z
  rw [remaining,deficit,product_c,product_c]
  ring

end Experiment
end ThreeSat.Info
