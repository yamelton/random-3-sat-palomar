module
public import ThreeSat.Limit.Base
import all ThreeSat.Limit.Base
@[expose] public section

open Set Filter Finset Real Metric
open scoped Classical Topology
noncomputable section

namespace ThreeSat.Limit

open ThreeSat.Stencil ThreeSat.Enclosure ThreeSat.Packet ThreeSat.Linear
open scoped ComplexConjugate
set_option exponentiation.threshold 1024

open MeasureTheory ThreeSat.Info ThreeSat.Tree ThreeSat.Mellin ThreeSat.Thin ThreeSat.Coordinate
open scoped NNReal

open ThreeSat.Radar ThreeSat.Analytic ThreeSat.Spectrum ThreeSat.Weights

open ThreeSat.Stability ThreeSat.Hardy ThreeSat.Reference ThreeSat.Quadrature ThreeSat.Mesh

open ThreeSat.Blind ThreeSat.Tint

open ThreeSat.Prior


variable {E : Experiment} {U : Process} {P : PriorTable} {h : ℤ}

theorem bend_ok (h : ℤ) (k l : ℕ) :
    (Curvature.up (Curvature.B (k+2+l))^2 +
      Curvature.up (Curvature.R k)*Curvature.up (Curvature.L l)*funds (atH h)) * D ≤
        (bend constants h k l:ℝ) := by
  let b := Curvature.B (k+2+l)
  let r := Curvature.R k
  let s := Curvature.L l
  have he := (floor_bounds (((b:ℤ)^2*span+(r:ℤ)*s*loss h)*D)
    (show (0:ℤ)<10^18*span by decide)).2
  rw [← loss_eq,atH_eq]
  let a := ((b:ℤ)^2*span+(r:ℤ)*s*loss h)*D/(10^18*span)
  change ((Curvature.up b)^2+Curvature.up r*Curvature.up s*((loss h:ℝ)/10^8))*D ≤
    ((↑(a+1)):ℝ)
  rw [Int.cast_add,Int.cast_one]
  simp only [Int.cast_add,Int.cast_mul,Int.cast_pow,Int.cast_natCast,Int.cast_ofNat,
    show (span:ℝ)=10^8 by norm_num [span]] at he
  unfold Curvature.up a
  linarith only [he]

theorem Data.priced (s : Data E U P) (hl : atH h ≤ Coordinate.H E.warning)
    {i j k : ℕ} (hj : l j ≤ 24) (hk : k ≤ 70) (hi : k+2 ≤ n i) :
    C E i j^2 * (D:ℝ) ≤ (bend constants h k (l j):ℝ) := by
  have hr := Curvature.ratio k hk
  have ht := Curvature.tail (l j) hj
  have he := (Curvature.moment_bound (E:=E.warning) (s.cal.power 1) hr ht).trans
    (mul_le_mul_of_nonneg_left (s.loss hl) (mul_nonneg hr.1 ht.1))
  rw [Experiment.warning_c,Experiment.warning,Experiment.power_b] at he
  have hv := s.caps (k+2+l j) (by omega)
  have hc : C E i j ≤ E.c (k+2) (l j) := Curvature.c_mono E hi le_rfl
  refine le_trans (mul_le_mul_of_nonneg_right ?_ dpos.le) (bend_ok h k (l j))
  exact (pow_le_pow_left₀ (E.c_range _ _).1 hc 2).trans
    ((sub_le_iff_le_add'.mp he).trans (add_le_add (pow_le_pow_left₀ (Prior.nonneg _ _) hv 2) le_rfl))

theorem Data.best (s : Data E U P) (hl : atH h ≤ Coordinate.H E.warning)
    {i j : ℕ} (hj : l j ≤ 24) (k : ℕ) (hk : k ≤ 71) (hi : k ≤ n i-1) :
    C E i j^2 * (D:ℝ) ≤ (Limit.best constants h (l j) k:ℝ) := by
  induction k with
  | zero => exact trivial _ _ _
  | succ k ih =>
    rw [Limit.best,Int.cast_min]
    exact le_min (ih (by omega) (by omega)) (s.priced hl hj (by omega) (by omega))

theorem Data.side (s : Data E U P) (hl : atH h ≤ Coordinate.H E.warning)
    (i j : ℕ) :
    C E i j^2 * (D:ℝ) ≤ (Limit.side constants h (n i) (l j):ℝ) := by
  rw [Limit.side]
  split
  next hj => exact s.best hl hj _ (min_le_right _ _) (min_le_left _ _)
  exact trivial _ _ _

end ThreeSat.Limit
