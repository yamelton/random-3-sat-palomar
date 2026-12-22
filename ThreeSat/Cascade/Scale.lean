module
public import ThreeSat.Cascade.Small
import all ThreeSat.Cascade.Small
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


structure Scaled (G : Limit.Grid) (b : Band) (v : Big) : Prop where
  sizes : Sizes right.size v
  bound : ∀ i < left.size, ∀ j < right.size-first,
    maxRate*(1026/1000)*sizeD G i (first+j)^2 ≤
      (1-b.reserve)*radius v (first+j)^2

variable {E : Experiment} {G : Limit.Grid} {b : Band} {v : Big} {A : Chart}

theorem scale_ineq {a y : ℤ}
    (h : bar*amp*a^2 ≤ 1000*(Limit.scale-b.res)*y^2) :
    maxRate*(1026/1000)*lift a R^2 ≤ (1-b.reserve)*lift y R^2 := by
  have he : (bar:ℝ)*1026*(a:ℝ)^2 ≤ 1000*((Limit.scale:ℝ)-b.res)*(y:ℝ)^2 := by
    exact_mod_cast h
  have hr := Rpos
  have hs := scale_pos
  unfold maxRate Band.reserve atRate lift
  field_simp
  linarith only [he]

theorem scaled (h : scales left right G b v = true) : Scaled G b v := by
  simp only [scales,rangeAll,List.all_eq_true,List.mem_range] at h
  have he (j : ℕ) (hj : j < right.size-first) := h (first+j) (by omega)
  refine ⟨⟨enough,(shape_ok form_right).2.1,?_,?_⟩,?_⟩
  · intro j hj
    have hu := h j (hj.trans_le enough)
    rw [if_pos hj,decide_eq_true_eq] at hu
    simp [radius,hu,lift,Rpos.ne']
  · intro j hj
    have hu := he j hj
    simp only [if_neg (show ¬first+j < first by omega),Bool.and_eq_true,decide_eq_true_eq] at hu
    exact div_pos (by exact_mod_cast hu.1) Rpos
  intro i hi j hj
  have hu := he j hj
  simp only [if_neg (show ¬first+j < first by omega),Bool.and_eq_true,decide_eq_true_eq] at hu
  simp only [List.all_eq_true,List.mem_range,decide_eq_true_eq] at hu
  exact scale_ineq (hu.2 i hi)

theorem large_at (h : Scaled G b v) (ha : Valid true A)
    {r : ℕ} (hr : r ≤ A.size) (d : Mat) (j : ℕ) (hj : j < right.size-first) :
    maxRate * (∑ k ∈ range r,
      ‖columnAt A (scaleD G d) k (first+j)‖^2 / radius v (first+j)^2) ≤
      (1-b.reserve) * ∑ i ∈ range left.size, d i (first+j)^2 := by
  have he : Limited A left.size (1026/1000) := by
    simpa [Radar.slope,nodes,Radar.ceiling] using ha.op
  let f := fun i => scaleD G d i (first+j)
  have hu : ∑ k ∈ range r, ‖columnAt A (scaleD G d) k (first+j)‖^2 ≤
      1026/1000*len left.size f :=
    (sum_le_sum_of_subset_of_nonneg (range_mono hr) (fun _ _ _ => sq_nonneg _)).trans (he f)
  rw [← sum_div,← mul_div_assoc,div_le_iff₀ (pow_pos (h.sizes.pos j hj) 2)]
  refine (mul_le_mul_of_nonneg_left hu max_pos.le).trans ?_
  simp only [len,mul_sum,sum_mul]
  refine sum_le_sum fun i hi => ?_
  simp only [f,scaleD,mul_pow]
  linarith only [mul_le_mul_of_nonneg_right (h.bound i (mem_range.mp hi) j hj)
    (sq_nonneg (d i (first+j)))]

theorem large_estimate (h : Scaled G b v) (ha : Valid true A)
    {r : ℕ} (hr : r ≤ A.size) (d : Mat) :
    maxRate*(∑ k ∈ range r, len (more right.size) (largeVec A (scaleD G d) v k)) ≤
      (1-b.reserve)*massLarge d := by
  simp only [large_length,massLarge,Euclid.energy,Euclid.total,strip]
  rw [sum_comm,sum_comm (s:=range left.size),mul_sum,mul_sum]
  exact sum_le_sum fun j hj => large_at h ha hr d j (mem_range.mp hj)

end ThreeSat.Cascade
