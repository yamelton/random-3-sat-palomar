module
public import MeasurePort
public import ThreeSat.Weak.Support
import all ThreeSat.Weak.Support
@[expose] public section


/-! Every nonempty open subinterval receives mass. A single positive
support point generates arbitrarily small ones by multiplication. -/
open MeasureTheory Filter Finset ThreeSat.Discrete Real TopologicalSpace
open scoped Classical Topology NNReal BoundedContinuousFunction
noncomputable section

namespace ThreeSat.Weak

open Tree Stability


variable (T : Process)

theorem some_positive : ∃ x ∈ T.data.ν.support, 0 < x.val := by
  by_contra! h
  have he : T.meanX = 0 := by
    change (∫ x, x.val^(1:ℕ) ∂T.data.ν) = 0
    refine Eq.trans ?_ (show (∫ _ : Msg, (0:ℝ) ∂T.data.ν) = 0 by simp)
    apply integral_congr_ae
    filter_upwards [Measure.support_mem_ae] with x hx
    simp only [pow_one]
    exact le_antisymm (h x hx) x.2.1
  linarith only [he,T.meanX_bounds.1]

theorem mesh {q : ℝ} (hq : q ∈ Set.Ioo (0:ℝ) 1) (z : Msg) :
    ∃ k : ℕ, |(1-(1-q)^k)-z.val| ≤ q := by
  have hh : 0 ≤ 1-q := sub_nonneg.mpr hq.2.le
  have hs : ∃ n : ℕ, z.val ≤ 1-(1-q)^n := by
    obtain ⟨n,hn⟩ := ((tendsto_pow_atTop_nhds_zero_of_lt_one hh
      (sub_lt_self _ hq.1)).eventually_lt_const (sub_pos.mpr z.2.2)).exists
    exact ⟨n,by linarith only [hn]⟩
  let k := Nat.find hs
  have hk : z.val ≤ 1-(1-q)^k := Nat.find_spec hs
  refine ⟨k,?_⟩
  rw [abs_of_nonneg (sub_nonneg.mpr hk)]
  cases e : k with
  | zero => rw [pow_zero]; linarith only [z.2.1,hq.1]
  | succ n =>
    have hn := lt_of_not_ge (Nat.find_min hs (m := n) (show n < k by omega))
    have ht := mul_le_of_le_one_left hq.1.le
      (show (1-q)^n ≤ 1 from pow_le_one₀ hh (sub_le_self _ hq.1.le))
    rw [pow_succ]
    linarith only [hn,ht]

variable (hr : 0 < (T.rate:ℝ))
include hr

theorem reproduce {x y : Msg} (hx : x ∈ T.data.ν.support) (hy : y ∈ T.data.ν.support)
    (k : ℕ) :
    ∃ w ∈ T.data.ν.support, w.val = 1-(1-x.val*y.val)^k := by
  let p := strength (x,y)
  let A (i : ℕ) := signOutput i (fun _ => p)
  have he (i) : A i ∈ T.data.μ.support := by
    haveI : IsProbabilityMeasure ((T.data.ν.prod T.data.ν).map strength) :=
      Measure.isProbabilityMeasure_map strength_meas.aemeasurable
    rw [← T.signs]
    exact support_mix hr sign_cont (fun _ => support_map strength_cont (support_product hx hy))
  refine ⟨message (A 0,A k),?_,?_⟩
  · have hh := support_map message_cont (support_product (he 0) (he k))
    rw [show (T.data.μ.prod T.data.μ).map message = T.data.ν from T.data.fixed] at hh
    exact hh
  have hA (i : ℕ) : (A i).val = (1-x.val*y.val)^i := by
    simp [A,signOutput,p,strength]
  change root (A 0) (A k) = _
  rw [hA,hA,pow_zero,root,Stability.norm]
  rw [one_mul,one_mul,add_sub_cancel_right,div_one]

theorem powers_in {x : Msg} (hx : x ∈ T.data.ν.support) (i : ℕ) :
    ∃ w ∈ T.data.ν.support, w.val = x.val^(i+1) := by
  induction i with
  | zero => exact ⟨x,hx,(pow_one _).symm⟩
  | succ i ih =>
    obtain ⟨y,hy,he⟩ := ih
    obtain ⟨w,hw,hh⟩ := reproduce T hr hy hx 1
    exact ⟨w,hw,by rw [hh,pow_one,sub_sub_cancel,he,pow_succ _ (i+1)]⟩

theorem full (z : Msg) : z ∈ T.data.ν.support := by
  rw [← Measure.isClosed_support.closure_eq,Metric.mem_closure_iff]
  intro ε he
  obtain ⟨x,hx,hp⟩ := some_positive T
  obtain ⟨n,hn⟩ := ((tendsto_pow_atTop_nhds_zero_of_lt_one x.2.1 x.2.2).eventually_lt_const he).exists
  obtain ⟨y,hy,ha⟩ := powers_in T hr hx n
  have hq : y.val*x.val ∈ Set.Ioo (0:ℝ) 1 :=
    ⟨mul_pos (by rw [ha]; positivity) hp,
      (mul_le_of_le_one_right y.2.1 x.2.2.le).trans_lt y.2.2⟩
  obtain ⟨k,hk⟩ := mesh hq z
  obtain ⟨w,hw,hh⟩ := reproduce T hr hy hx k
  refine ⟨w,hw,?_⟩
  rw [dist_comm,Subtype.dist_eq,Real.dist_eq,hh]
  exact hk.trans_lt ((mul_le_of_le_one_right y.2.1 x.2.2.le).trans_lt
    (by rw [ha]; exact (pow_le_pow_of_le_one x.2.1 x.2.2.le (Nat.le_succ n)).trans_lt hn))

end ThreeSat.Weak
