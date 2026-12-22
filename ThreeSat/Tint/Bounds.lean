module
public import ThreeSat.Tint.Round
import all ThreeSat.Tint.Round
public import ThreeSat.Tint.Axis
import all ThreeSat.Tint.Axis
@[expose] public section

open Set Filter Finset Real Metric
open scoped Classical Topology
noncomputable section

namespace ThreeSat.Tint

open ThreeSat.Stencil ThreeSat.Enclosure ThreeSat.Packet ThreeSat.Linear
open scoped ComplexConjugate
set_option exponentiation.threshold 1024

open MeasureTheory ThreeSat.Info ThreeSat.Tree ThreeSat.Mellin ThreeSat.Thin ThreeSat.Coordinate
open scoped NNReal

open ThreeSat.Radar ThreeSat.Analytic ThreeSat.Spectrum ThreeSat.Weights

open ThreeSat.Stability ThreeSat.Hardy ThreeSat.Reference ThreeSat.Quadrature ThreeSat.Mesh

open ThreeSat.Blind


def Accurate (E : Experiment) (r : ℝ≥0) (t : Phase.Table) :=
  ∀ j < J, ∀ k < K, Holds (Phase.cell t j k) (Phase.value E.prior r (Phase.arg D0 j k))

variable {E : Experiment} {r : ℝ≥0} {t : Phase.Table}

theorem accurate {a : Chart} (ha : paid a (marks atoms) = true) (h : Phase.Input E.prior r) :
    Accurate E r (levels a) := fun _ hj _ hk => levels_ok ha h hj hk

theorem Accurate.center (ht : Accurate E r t) {j : ℕ} (hj : j < J) :
    Analytic.ceiling E r (j/2) ≤ lift (ceiling t j) R := by
  have he := ht j hj 0 (by decide)
  rw [Phase.zero_val] at he
  rw [ceiling,lift_min Rpos,show lift 0 R = 0 by simp [lift]]
  exact le_min (mul_nonpos_of_nonneg_of_nonpos (by positivity)
    (sub_nonpos.mpr (prior_le _ (by positivity)))) (high he Rpos)

theorem aligned (q : Key) :
    (rowT D0 q).val.re+1 = ((q.1+1:ℕ):ℝ)/2 := by
  change ((q.1:ℝ)-1)/2+1=_
  push_cast; ring

theorem Accurate.roof (ht : Accurate E r t) (h : E.Calibrated) (p q : Key) (hq : q.1 ≤ 40)
    {g : ℤ} (hg : 2*(r:ℝ)*Polarized.height E ≤ lift g R) :
    level E r (rowS D0 p) (rowT D0 q) ≤ lift (Tint.roof t g (decide (p.1=0)) q.1) R := by
  have hc := ht.center (j:=q.1+1) (by unfold J; omega)
  rw [← aligned q] at hc
  by_cases hp : p.1=0
  · rw [Tint.roof,if_pos (decide_eq_true hp),lift_min Rpos,lift_add]
    refine le_min ?_ ?_
    · have he := level_cap h r (rowS D0 p) (rowT D0 q)
      rw [show (rowT D0 q).val.re+1/2=q.1/2 by change ((q.1:ℝ)-1)/2+1/2=_; ring] at he
      exact he.trans (ht.center (by unfold J; omega))
    have he := Polarized.level_up E r (rowS D0 p) (rowT D0 q)
    rw [axis_erase h] at he
    exact he.trans (add_le_add hc hg)
  rw [Tint.roof,if_neg (by simp [hp])]
  refine (level_cap_one h r ?_ _).trans hc
  change 1 ≤ ((p.1:ℝ)+1)/2
  linarith [show (1:ℝ) ≤ p.1 by exact_mod_cast Nat.pos_of_ne_zero hp]

theorem level_min (h : E.Calibrated) (hr : 2*(r:ℝ) ≤ 13) (s : Front) (t : Rear) :
    -26 ≤ level E r s t := by
  have he := (abs_le.mp ((Complex.abs_re_le_norm _).trans (unit_out h s t))).1
  unfold level
  linarith only [mul_le_mul_of_nonneg_left he r.coe_nonneg,hr]

theorem bounds (ht : Accurate E.warning r t) (h : E.Calibrated) (hr : 2*(r:ℝ) ≤ 13)
    (pol : Bool) (p q : Key) (hj : rank pol p q < J) (hk : drift pol p q < K) :
    let j := rank pol p q
    let k := drift pol p q
    level (anchor E pol).warning r (rowS D0 p) (rowT D0 q) ∈
      Icc (lift (bot t j k) R) (lift (top t j k) R) := by
  have he := ht _ hj _ hk
  have hc := ht.center hj
  have hu := Phase.ceiling_bound E.warning r (w:=Phase.arg D0 (rank pol p q) (drift pol p q))
    (by change -1/2 ≤ ((rank pol p q:ℕ):ℝ)/2; linarith [Nat.cast_nonneg (α:=ℝ) (rank pol p q)])
  have hv := level_min (show (anchor E pol).warning.Calibrated from (anchor_cal h pol).power 1)
    hr (rowS D0 p) (rowT D0 q)
  rw [axis h] at hv
  dsimp only
  rw [axis h,Set.mem_Icc,bot,top,lift_min Rpos,lift_max Rpos,
    show lift (-26*R) R = -26 by norm_num [lift,R]]
  exact ⟨max_le hv (low he Rpos),le_min (hu.trans hc) (high he Rpos)⟩

end ThreeSat.Tint
