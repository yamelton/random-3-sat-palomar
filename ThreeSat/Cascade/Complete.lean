module
public import ThreeSat.Cascade.Angle
import all ThreeSat.Cascade.Angle
public import ThreeSat.Slope.Estimate
import all ThreeSat.Slope.Estimate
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
    {A B : Chart} {t : Forms} {v : Big} {p : Array Big}

theorem small_estimate (a : Valid true A) (hr : b.r ≤ A.size)
    (w : Limit.Good E G) (h : lowCheck A left right G b t = true) (d : Mat) :
    maxRate * (∑ k ∈ range b.r, quad small (readS (get t k)) (smallVec A (scaleD G d) k))
      ≤ (1-b.ε)*massSmall d+b.θ'*smallDot (scaleD G d)^2 := by
  have he := low_good a hr w h (flat d)
  rw [core_quad,flat_len,flat_rank] at he
  rw [← forms_eq]
  exact sub_nonneg.mp he

theorem grid_estimate (hv : Sizes right.size v) (h : Config b)
    (hs : b.s ≤ 12000)
    (hp : highCheck B right.size b.s b v (maxQ p b.r b.s) = true)
    (hq : ∀ k < b.r, Exact (get p k) b.s) (A : Chart) (u : Mat) :
    2*Slope.energyQ b.r b.s (Slope.prices p) (U A B u) ≤
      (∑ k ∈ range b.r, quad small
        (readS (get (smallForms B right.size b v p) k)) (smallVec A u k)) +
      (∑ k ∈ range b.r, len (more right.size) (largeVec A u v k)) := by
  rw [Slope.energyQ,Euclid.total,mul_sum,← sum_add_distrib]
  refine sum_le_sum fun k hk => ?_
  have hi := mem_range.mp hk
  refine le_trans (le_of_eq ?_) (row_bound hv h hs hp hi (hq k hi)
    (smallVec A u k) (largeVec A u v k))
  rw [weightedSum,mul_sum]
  refine sum_congr rfl fun l _ => ?_
  rw [← two_blocks hv,mul_assoc]
  rfl

theorem full (ha : Valid true A) (hb : Valid false B)
    (hr : b.r ≤ A.size) (hs : b.s ≤ B.size)
    (h : Config b) (w : Limit.Good E G)
    (ht : verify A B left right G b p = true)
    (hq : ∀ k < b.r, Exact (get p k) b.s) (d : Mat) :
    2*maxRate*Slope.energyQ b.r b.s (Slope.prices p) (U A B (scaleD G d)) ≤
      (1-b.ε)*Euclid.energy left.size right.size d + b.θ*dotF (scaleD G d)^2 := by
  simp only [verify,Bool.and_eq_true] at ht
  obtain ⟨⟨⟨hv,ht⟩,hp⟩,hl⟩ := ht
  have hy := scaled hv
  have he := grid_estimate hy.sizes h (hs.trans (size_bound hb.shape)) hp hq A (scaleD G d)
  rw [mass_split]
  linarith only [mul_le_mul_of_nonneg_left he max_pos.le, angle_cost ht h d,
    small_estimate ha hr w hl d,large_estimate hy ha hr d]

end ThreeSat.Cascade
