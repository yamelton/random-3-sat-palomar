module
public import ThreeSat.Curvature.Peak
import all ThreeSat.Curvature.Peak
public import ThreeSat.Curvature.Height
import all ThreeSat.Curvature.Height
@[expose] public section


/-! A curvature budget for each of the entries in the diagonal estimate. -/
open MeasureTheory Set Real Finset Filter ThreeSat.Stability ThreeSat.Info
open scoped ComplexConjugate NNReal Classical Topology
noncomputable section

namespace ThreeSat.Curvature

open ThreeSat.Tree ThreeSat.Thin ThreeSat.Extremum ThreeSat.Mellin

open ThreeSat.Polarized

open ThreeSat.Coordinate ThreeSat.Analytic
open Complex (I)


theorem poly_bound {n : ℕ} {R p v : ℝ} (h : Ratio n R)
    (hp : p ∈ Ioc (0:ℝ) 1) (hv : v ∈ Icc (0:ℝ) 1) :
    (1-v)^(n+2) - (1-p)^(n+2) - (-((n:ℝ)+2)*(1-p)^(n+1))*(v-p) ≤
      (3*R)*loss ζ v p := by
  refine below (f:=fun t => (1-t)^(n+2)) (g:=fun t => -((n:ℝ)+2)*(1-t)^(n+1))
    (h:=fun t => factor n*(1-t)^n) (by fun_prop) ?_ ?_ (by norm_num [ζ]) ?_ hp hv
  · intro t _
    convert (((hasDerivAt_id' t).const_sub 1).pow (n+2)) using 1
    norm_num
    ring
  · intro t _
    convert ((((hasDerivAt_id' t).const_sub 1).pow (n+1)).const_mul (-((n:ℝ)+2))) using 1
    norm_num [factor]; ring
  intro t ht
  exact (h.bound ht).trans_eq (by ring)

variable {n l : ℕ} {R L : ℝ} {E : Experiment}

theorem moment_point (hr : Ratio n R) (hl : Tail l L) (p : Point) :
    mixed (n+2) l p - x p^(n+2+l) -
      ((n:ℝ)+2)*(mixed 1 (n+1+l) p - x p^(n+2+l)) ≤
      3*R*L*charge ζ p := by
  have he := mul_le_mul_of_nonneg_right
    (poly_bound hr (pre_ok p) (post_ok p)) (pow_nonneg (xr p).1 l)
  have hx := hl.bound (pre_ok p)
  rw [show 1-pre p=x p by simp [pre]] at hx
  have hw := he.trans (mul_le_mul_of_nonneg_left hx
    (mul_nonneg (mul_nonneg (by norm_num) hr.1)
      (loss_nonneg (by norm_num [ζ]) (by norm_num [ζ]) (pre_ok p) (post_ok p))))
  rw [show 1-post p=X p by simp [post],show 1-pre p=x p by simp [pre],
    show post p-pre p=x p-X p by unfold post pre; ring] at hw
  change _ ≤ 3*R*L*(loss ζ (post p) (pre p)*√((pre p)⁻¹))
  rw [Info.mixed,Info.mixed,pow_one,pow_add _ (n+1) l,pow_add _ (n+2) l,pow_succ (x p) (n+1)]
  rw [pow_succ (x p) (n+1)] at hw
  linarith only [hw]

theorem moment_bound (h : E.Calibrated) (hr : Ratio n R) (hl : Tail l L) :
    E.c (n+2) l - E.b (n+2+l) ≤ R*L*shortfall E := by
  have hi := E.b_mean (n+2+l)
  have hw := (((E.c_mean (n+2) l).sub hi).sub
    (((E.c_mean 1 (n+1+l)).sub hi).scale (n+2))).mono
    ((short_mean h).scale (3*R*L)) (moment_point hr hl)
  rw [h,show n+1+l+1=n+2+l by omega,sub_self,mul_zero,sub_zero] at hw
  exact hw.trans_eq (by ring)

theorem moment_sq (h : E.Calibrated) (hr : Ratio n R) (hl : Tail l L)
    (hs : shortfall E.warning ≤ 4/10000) :
    E.c (n+2) l ^ 2 ≤ E.b (n+2+l)^2 + R*L*(4/10000) := by
  have hw := (moment_bound (E:=E.warning) (h.power 1) hr hl).trans
    (mul_le_mul_of_nonneg_left hs (mul_nonneg hr.1 hl.1))
  rw [Experiment.warning_c,Experiment.warning,Experiment.power_b] at hw
  linarith only [hw]

theorem c_mono (E : Experiment) {n' l' : ℕ} (hn : n ≤ n') (hl : l ≤ l') :
    E.c n' l' ≤ E.c n l := by
  refine (E.c_mean n' l').mono (E.c_mean n l) fun p => ?_
  exact mul_le_mul (pow_le_pow_of_le_one (Xr p).1 (Xr p).2 hn)
    (pow_le_pow_of_le_one (xr p).1 (xr p).2.le hl)
    (pow_nonneg (xr p).1 _) (pow_nonneg (Xr p).1 _)

end ThreeSat.Curvature
