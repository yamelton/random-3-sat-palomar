module
public import ThreeSat.Slope.Price
import all ThreeSat.Slope.Price
public import ThreeSat.Tint.Bounds
import all ThreeSat.Tint.Bounds
@[expose] public section

open Set Filter Finset Real Metric
open scoped Classical Topology
noncomputable section

namespace ThreeSat.Slope

open ThreeSat.Stencil ThreeSat.Enclosure ThreeSat.Packet ThreeSat.Linear
open scoped ComplexConjugate
set_option exponentiation.threshold 1024

open MeasureTheory ThreeSat.Info ThreeSat.Tree ThreeSat.Mellin ThreeSat.Thin ThreeSat.Coordinate
open scoped NNReal

open ThreeSat.Radar ThreeSat.Analytic ThreeSat.Spectrum ThreeSat.Weights

open ThreeSat.Stability ThreeSat.Hardy ThreeSat.Reference ThreeSat.Quadrature ThreeSat.Mesh

open ThreeSat.Tint


theorem nonpos (t : Phase.Table) (j : ℕ) : Tint.ceiling t j ≤ 0 := min_le_left _ _

theorem upper_nonpos (t : Phase.Table) (j k : ℕ) : lift (Tint.top t j k) R ≤ 0 :=
  div_nonpos_of_nonpos_of_nonneg (by exact_mod_cast
    ((min_le_left _ _).trans (nonpos t j) : Tint.top t j k ≤ 0)) Rpos.le

theorem base_of_bounds {u : ℝ} {t : Phase.Table} {j k : ℕ}
    (h : u ∈ Icc (lift (bot t j k) R) (lift (Tint.top t j k) R)) (hu : -26 ≤ u) :
    Base u (fixed t j k) := by
  have he : lift (Tint.top t j k) R ∈ Icc (-26:ℝ) 0 :=
    ⟨hu.trans h.2,upper_nonpos t j k⟩
  refine ⟨he,h.2,?_,positive_ok he⟩
  change min 1 (lift (Tint.top t j k) R - u) ≤ lift (min R (Tint.top t j k-bot t j k)) R
  rw [lift_min Rpos,show lift R R=1 by simp [lift,Rpos.ne']]
  refine min_le_min le_rfl ?_
  exact (sub_le_sub le_rfl h.1).trans_eq (by simp only [lift,Int.cast_sub,sub_div])

theorem top_of_bounds {u : ℝ} {t : Phase.Table} {g : ℤ} {b : Bool} {j : ℕ}
    (h : u ≤ lift (Tint.roof t g b j) R) (hu : -26 ≤ u) :
    Top u (roof t g b j) := by
  have hh : Tint.roof t g b j ≤ 0 := by
    unfold Tint.roof
    split
    · exact (min_le_left _ _).trans (nonpos _ _)
    exact nonpos _ _
  have he : lift (Tint.roof t g b j) R ∈ Icc (-26:ℝ) 0 :=
    ⟨hu.trans h,div_nonpos_of_nonpos_of_nonneg (by exact_mod_cast hh) Rpos.le⟩
  exact ⟨he,h,(positive_ok he).bound⟩

variable {E : Experiment} {r : ℝ≥0} {t : Phase.Table}

theorem real_bounds (ht : Tint.Accurate E.warning r t) (h : E.Calibrated) (hr : 2*(r:ℝ) ≤ 13)
    {g : ℤ} (hg : 2*(r:ℝ)*Polarized.height E.warning ≤ lift g R) (pol : Bool)
    {p q : Beam} {n m : ℕ} (hp : fits n p = true) (hq : fits m q = true) :
    Base (level (anchor E pol).warning r (colS p) (colT q))
      (atFixed (catalog t) pol p.key q.key) ∧
    Top (level E.warning r (colS p) (colT q))
      (atRoof (ceils t g) p.key q.key) := by
  obtain ⟨ha,hb,_⟩ := fits_ok hp
  obtain ⟨hc,hd,_⟩ := fits_ok hq
  obtain ⟨hj,hk⟩ := axes (pol:=pol) ha hc hb hd
  have hi : q.key.1 < 41 := by omega
  constructor
  · rw [atFixed,catalog,arr_lookup _ hj,arr_lookup _ hk]
    exact base_of_bounds (Tint.bounds ht h hr _ _ _ hj hk)
      (level_min ((anchor_cal h pol).power 1) hr _ _)
  have he := top_of_bounds (ht.roof (show E.warning.Calibrated from h.power 1) p.key q.key hc hg)
    (level_min (h.power 1) hr _ _)
  by_cases hv : p.key.1=0
  · simp only [atRoof,ceils,if_pos hv,arr_lookup _ hi,decide_eq_true hv] at he ⊢
    exact he
  simp only [atRoof,ceils,if_neg hv,arr_lookup _ hi,decide_eq_false hv] at he ⊢
  exact he

end ThreeSat.Slope

