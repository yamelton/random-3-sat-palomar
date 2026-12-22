module
public import ThreeSat.Thin.Action
import all ThreeSat.Thin.Action
public import ThreeSat.Thin.Derivative
import all ThreeSat.Thin.Derivative
@[expose] public section


/-! A single mean value argument on any finite projection of the moments. -/
open MeasureTheory Set Real Finset ThreeSat.Stability ThreeSat.Info
open scoped NNReal Classical Topology
noncomputable section

namespace ThreeSat.Thin


open ThreeSat.Tree

def projection (N L : ℕ) (u v : Array2) := ∑ l ∈ range L, ∑ i ∈ range N, weight i*u i l*v i l
def response (N L : ℕ) (u v : Array2) (p : Point) :=
  projection N L u (fun i l => kernel N L v i l p)

theorem projection_self (N L : ℕ) (u : Array2) :
    projection N L u u = size L (side N u) ^ 2 := by
  rw [size_sq]
  simp only [projection,side_sq]
  simp only [sq,mul_assoc]

theorem response_le (N L : ℕ) (u v : Array2) (p : Point) :
    response N L u v p ≤ √(post p) * form L (side N u) (side N v) p := by
  unfold response projection kernel form
  rw [mul_sum]
  refine sum_le_sum fun l _ => ?_
  simp only [mul_sum]
  rw [sum_comm]
  refine sum_le_sum fun k _ => ?_
  have hb := B_nn (Ioc_subset_Icc_self (pre_ok p)) l k
  convert mul_le_mul_of_nonneg_left (side_bound (post_ok p) N u v l k) hb using 1
  · simp only [mul_sum,mul_assoc,mul_left_comm,mul_comm]
  · ring

theorem form_le {c : ℝ} (hc : 0 < c) (L : ℕ) (u v : Vec) (p : Point) :
    √(post p) * form L u v p ≤
      post p * form L u v p + size L u * size L v *
        (c*(X p*(1-X p)) + xGap p / (4*c)) := by
  have he : post p ≤ √(post p) := Real.le_sqrt_of_sq_le
    (by rw [sq]; exact mul_le_of_le_one_right (post_ok p).1 (post_ok p).2)
  have hh := mul_le_mul_of_nonneg_left (pre_bound (pre_ok p) L u v) (sub_nonneg.mpr he)
  have hu := mul_le_mul_of_nonneg_left (error_point hc p)
    (mul_nonneg (size_nn L u) (size_nn L v))
  rw [← sub_le_iff_le_add',← sub_mul]
  exact hh.trans (by rw [mul_left_comm]; exact hu)

variable {E : Experiment} {r : ℝ≥0} {P : Process} {c : ℝ}

theorem integrate_bound (h : E.Calibrated) (hp : E.prior = P.data.μ.map lack)
    (hc : 0 < c) (N L : ℕ) (u v : Array2) {d : ℝ}
    (hd : Mean E.law (fun p => (r:ℝ) * response N L u v p) d) :
    d ≤ (r:ℝ)*size L (side N u) *
      (size L (action P L (side N v)) + size L (side N v) *
        (c*E.hidden + inverse P / (4*c))) := by
  let a := side N u
  let b := side N v
  have he := (E.hidden_mean h).scale c
  have hi := ((form_mean h hp L a b).add ((he.add ((pre_inverse hp).div (4*c))).scale
    (size L a * size L b))).scale (r:ℝ)
  refine (hd.mono hi fun p => mul_le_mul_of_nonneg_left
    ((response_le N L u v p).trans (form_le hc L a b p)) r.2).trans ?_
  rw [mul_assoc (r:ℝ),mul_add (size L _),← mul_assoc (size L _) (size L _)]
  exact mul_le_mul_of_nonneg_left (add_le_add_right
    (Real.sum_mul_le_sqrt_mul_sqrt (range L) a (action P L b)) _) r.2

def curve (r : ℝ≥0) (E : Experiment) (N L : ℕ) (u : Array2) (t : ℝ) :=
  projection N L u (fun i l => value r E i l t)
def slopeAt (r : ℝ≥0) (E : Experiment) (N L : ℕ) (u : Array2) (t : ℝ) :=
  projection N L u (fun i l => deriv (value r E i l) t)

theorem curve_hasDeriv (r : ℝ≥0) (E : Experiment) (N L : ℕ) (u : Array2) (t : ℝ) :
    HasDerivAt (curve r E N L u) (slopeAt r E N L u t) t := by
  unfold curve slopeAt projection
  exact HasDerivAt.fun_sum fun l _ => HasDerivAt.fun_sum fun i _ =>
    (value_deriv _ _ _ _ _).const_mul _

theorem projected (h : E.Calibrated) (r : ℝ≥0) (N L : ℕ) (u : Array2) :
    ∃ t, ∃ ht : t ∈ Icc (0:ℝ) 1, Mean ((path E ht).sign r).law
      (fun p => (r:ℝ)*response N L u E.deficit p) (projection N L u (E.sign r).deficit) := by
  obtain ⟨t,ht,he⟩ := exists_hasDerivAt_eq_slope (curve r E N L u)
    (slopeAt r E N L u) zero_lt_one
    (fun s _ => (curve_hasDeriv _ _ _ _ _ s).continuousAt.continuousWithinAt)
    (fun s _ => curve_hasDeriv _ _ _ _ _ s)
  have ht' := Ioo_subset_Icc_self ht
  refine ⟨t,ht',?_⟩
  have hw := Mean.finite_sum (range L) (fun l hl =>
    Mean.finite_sum (range N) fun i hi =>
      (value_mean r h (mem_range.mp hi) (mem_range.mp hl) ht').scale (weight i*u i l))
  refine hw.congr ?_ ?_
  · intro p
    simp only [response,projection,mul_sum,mul_left_comm]
  · simpa only [slopeAt,projection,curve,value_start _ h,value_end,mul_zero,
      sum_const_zero,sub_zero,div_one] using he

end ThreeSat.Thin
