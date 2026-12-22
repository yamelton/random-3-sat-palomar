module
public import ThreeSat.Mellin.Exchange
import all ThreeSat.Mellin.Exchange
@[expose] public section


/-! The two-field isometry and the vanishing of the non-conjugated
product. These formulations include experiments with atoms at both endpoints. -/
open MeasureTheory Set Real Finset Filter ThreeSat.Stability ThreeSat.Info
open scoped ComplexConjugate NNReal Classical Topology
noncomputable section

namespace ThreeSat.Mellin

open ThreeSat.Tree ThreeSat.Thin ThreeSat.Extremum ThreeSat.Blind


namespace Frame
variable (F : Frame)
abbrev law := F.σ.prod F.τ

theorem front_sq (p : Point) :
    Mean F.σ (fun s => ‖atom s (post p)‖^2) (kernel (X p) (X p)) :=
  abs_square (f := fun s => atom s (post p)) (F.front (Xr p) (Xr p)).1
    (F.front (Xr p) (Xr p)).2

theorem rear_sq (p : Point) :
    Mean F.τ (fun t => ‖wave t.val (pre p)‖^2) ((1-x p*x p)⁻¹) :=
  abs_square (μ := F.τ) (a := (1-x p*x p)⁻¹) (f := fun t : Rear => wave t.val (pre p)) (F.rear (xr p) (xr p)).1
    (F.rear (xr p) (xr p)).2

theorem small_at (t : Rear) : Small F.σ (fun s => signal s t) := by
  refine ⟨?_,?_⟩
  · unfold Function.uncurry signal atom wave; fun_prop
  intro p
  have he := (F.front_sq p).mul (‖wave t.val (pre p)‖^2)
  simp_rw [signal,norm_mul,mul_pow]
  exact ⟨he.integrable,he.eq.le.trans ((mul_le_of_le_one_left (sq_nonneg _)
    (kernel_mem (Xr p) (Xr p)).2).trans (Mellin.rear_sq (pre_ok p) _))⟩

theorem small : Small F.law (fun z => signal z.1 z.2) := by
  refine ⟨signal_m,?_⟩
  intro p
  have he := (F.front_sq p).prod (F.rear_sq p)
  simp_rw [signal,norm_mul,mul_pow]
  have hw : 1-x p ≤ 1-x p*x p := sub_le_sub_left (mul_le_of_le_one_right
    (xr _).1 (xr _).2.le) 1
  refine ⟨he.integrable,he.eq.le.trans ?_⟩
  rw [← div_eq_mul_inv,xGap,← one_div]
  exact div_le_div₀ zero_le_one (kernel_mem (Xr _) (Xr _)).2 (xp _) hw

theorem prod_cancel (E D : Experiment) (t : Rear) :
    Integrable (fun s => osc E s t * osc D s t) F.σ ∧
    (∫ s, osc E s t * osc D s t ∂F.σ) = 0 := by
  have he := exchange E D (F.small_at t) (F.small_at t)
  simp_rw [osc_eq]
  refine ⟨he.1,he.2.trans ?_⟩
  have hw (p q : Point) :
      (∫ s, signal s t p * signal s t q ∂F.σ) = 0 := by
    simp only [signal,mul_mul_mul_comm (atom _ _)]
    rw [integral_mul_const,post,post,F.cancel (Xr p) (Xr q),zero_mul]
  simp_rw [hw]
  simp

theorem signal_prod (p q : Point) :
    (∫ z, signal z.1 z.2 p * conj (signal z.1 z.2 q) ∂F.law) = (pair p q:ℂ) := by
  have he (z : Node) :
      signal z.1 z.2 p * conj (signal z.1 z.2 q) =
      (atom z.1 (post p) * conj (atom z.1 (post q))) *
        (wave z.2.val (pre p) * conj (wave z.2.val (pre q))) := by
    rw [signal,signal,map_mul,mul_mul_mul_comm]
  simp_rw [he]
  rw [law,integral_prod_mul (fun s => atom s (post p)*conj (atom s (post q)))
    (fun t : Rear => wave t.val (pre p)*conj (wave t.val (pre q))),
    post,post,pre,pre,(F.front (Xr p) (Xr q)).2,(F.rear (xr p) (xr q)).2,pair,
    div_eq_mul_inv,Complex.ofReal_mul]

theorem parseval (E : Experiment) :
    Mean F.law (fun z => ‖osc E z.1 z.2‖^2) E.square := by
  have he := exchange E E F.small F.small.conjugate
  refine abs_square (μ := F.law) (a := E.square) (f := fun z : Node => osc E z.1 z.2) ?_ ?_
  · simp_rw [osc_eq,← integral_conj]
    exact he.1
  simp_rw [osc_eq,← integral_conj]
  refine he.2.trans ?_
  simp_rw [F.signal_prod]
  rw [integral_complex_ofReal,pair_eq]

end Frame

end ThreeSat.Mellin
