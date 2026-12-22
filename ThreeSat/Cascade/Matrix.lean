module
public import ThreeSat.Cascade.Complete
import all ThreeSat.Cascade.Complete
public import ThreeSat.Value.End
import all ThreeSat.Value.End
@[expose] public section

open Set Filter Finset Real Metric
open scoped Classical Topology
noncomputable section

namespace ThreeSat.Cascade

open ThreeSat.Enclosure ThreeSat.Packet ThreeSat.Linear
open scoped ComplexConjugate
set_option exponentiation.threshold 1024

open MeasureTheory ThreeSat.Info ThreeSat.Tree ThreeSat.Mellin ThreeSat.Thin ThreeSat.Coordinate
open scoped NNReal

open ThreeSat.Radar ThreeSat.Analytic ThreeSat.Spectrum 

open ThreeSat.Mesh

open ThreeSat.Tint hiding Chart

open ThreeSat.Euclid (Cap)

open ThreeSat.Blind


open ThreeSat.Limit (atRate atH sizeD center)


variable {E : Experiment} {G : Limit.Grid} {b : Band}
    {A B : Chart} {X : Slope.Sheet} {ρ : ℝ≥0}

theorem scaled_U (w : Limit.Good E G) (A B : Chart) :
    U A B (scaleD G (Value.d E G)) = U A B (Value.u E G) := by
  funext k l
  refine sum_congr rfl fun i hi => sum_congr rfl fun j hj => ?_
  rw [scaleD,Value.unit_d w (mem_range.mp hi) (mem_range.mp hj)]

theorem scaled_dot (w : Limit.Good E G) :
    dotF (scaleD G (Value.d E G)) = Value.angleD E G := by
  unfold dotF Value.angleD Euclid.dot
  apply Euclid.congr
  intro i hi j hj
  rw [scaleD,Value.unit_d w hi hj]

theorem matrix_bound (ha : Valid true A) (hb : Valid false B)
    (hr : b.r ≤ A.size) (hs : b.s ≤ B.size)
    (h : Config b) (w : Limit.Good E G)
    (ht : verify A B left right G b
      (Slope.sheet A B left.size right.size b.r b.s X).prices = true)
    (hq : ∀ i < b.r, ∀ j < b.s, Slope.field X Slope.cq i j ∈ Icc (0:ℝ) 1)
    (hρ : 2*(ρ:ℝ) ≤ maxRate) :
    Value.MatrixBound A B b E G ρ (Slope.field X Slope.cq) := by
  let p := (Slope.sheet A B left.size right.size b.r b.s X).prices
  have he (k : ℕ) (hk : k < b.r) (l : ℕ) (hl : l < b.s) :
      Slope.prices p k l = Slope.field X Slope.cq k l := Slope.exact_prices hk hl
  have hw : ∀ k < b.r, Exact (get p k) b.s := by
    intro k hk l hl
    change Slope.prices p k l ∈ _
    rw [he k hk l hl]
    exact hq _ hk _ hl
  have hu := full ha hb hr hs h w ht hw (Value.d E G)
  have hg : Slope.energyQ b.r b.s (Slope.prices p) (U A B (Value.u E G)) =
      Slope.energyQ b.r b.s (Slope.field X Slope.cq) (U A B (Value.u E G)) := by
    exact Euclid.congr fun k hk l hl => by rw [he _ hk _ hl]
  rw [scaled_U w,scaled_dot w,← Euclid.rsq,hg] at hu
  refine le_trans (mul_le_mul_of_nonneg_right
    (mul_le_mul_of_nonneg_left hρ (by norm_num : (0:ℝ) ≤ 2)) ?_) hu
  exact sum_nonneg fun k hk => sum_nonneg fun l hl => mul_nonneg
    (hq k (mem_range.mp hk) l (mem_range.mp hl)).1 (sq_nonneg _)

end ThreeSat.Cascade
