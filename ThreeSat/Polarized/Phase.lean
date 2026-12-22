module
public import ThreeSat.Polarized.Energy
import all ThreeSat.Polarized.Energy
@[expose] public section


/-! A phase attached to a pair of fields. Its integral against
the squared modulus is the real kernel determined by the two fields. -/
open MeasureTheory Set Real Finset Filter ThreeSat.Stability ThreeSat.Info
open scoped ComplexConjugate NNReal Classical Topology
noncomputable section

namespace ThreeSat.Polarized

open ThreeSat.Tree ThreeSat.Thin ThreeSat.Extremum ThreeSat.Mellin


def lift (a : Factor) (t : Rear) := (a.val:ℂ)*wave t.val a.val
def phase (p : Pair) (t : Rear) := lift p.1 t*conj (lift p.2 t)
def shrink (a : Factor) (z : Node) (p : Point) := lift a z.2 * signal z.1 z.2 p

theorem lift_le (a : Factor) (t : Rear) : ‖lift a t‖ ≤ 1 := by
  rw [lift,norm_mul,Complex.norm_real,Real.norm_eq_abs,abs_of_pos a.2.1]
  exact (mul_le_mul_of_nonneg_left (rear_le a.2 t) a.2.1.le).trans_eq (mul_inv_cancel₀ a.2.1.ne')

theorem phase_le (p : Pair) (t : Rear) : |(phase p t).re| ≤ 1 := by
  refine (Complex.abs_re_le_norm _).trans ?_
  rw [phase,norm_mul,Complex.norm_conj]
  exact mul_le_one₀ (lift_le _ _) (norm_nonneg _) (lift_le _ _)

@[fun_prop] theorem phase_m :
    Measurable (fun z : Pair × Rear => (phase z.1 z.2).re) := by
  unfold phase lift wave; fun_prop

theorem shrink_small (F : Frame) (a : Factor) :
    Small F.law (shrink a) := by
  refine ⟨?_,fun p => ?_⟩
  · unfold Function.uncurry shrink lift signal atom wave; fun_prop
  have hh := F.small.2 p
  have he (z : Node) : ‖shrink a z p‖^2 ≤ ‖signal z.1 z.2 p‖^2 := by
    rw [shrink,norm_mul]
    exact pow_le_pow_left₀ (by positivity)
      (mul_le_of_le_one_left (norm_nonneg _) (lift_le _ _)) _
  have hi := hh.1.mono' (Measurable.aestronglyMeasurable (show Measurable
      (fun z : Node => ‖shrink a z p‖^2) by unfold shrink lift signal atom wave; fun_prop))
    (ae_of_all _ fun z => by rw [Real.norm_eq_abs,abs_of_nonneg (sq_nonneg _)]; exact he _)
  exact ⟨hi,(integral_mono hi hh.1 he).trans hh.2⟩

theorem shift_ok (a : Factor) (p : Point) :
    1-a.val*pre p ∈ Ico (0:ℝ) 1 :=
  ⟨sub_nonneg.mpr (mul_le_one₀ a.2.2 (pre_ok p).1.le (pre_ok p).2),
    sub_lt_self _ (mul_pos a.2.1 (pre_ok p).1)⟩

theorem shift_kernel (p : Pair) (v w : Point) :
    p.1.val*p.2.val*((1-(1-p.1.val*pre v)*(1-p.2.val*pre w))⁻¹) =
      kernelK (U p) (W p) (x v) (x w) := by
  have hn := norm_pos p.1.2 p.2.2
  have he : Stability.norm p.1 p.2 * (1-argK (U p) (W p) (x v) (x w)) =
       1-(1-p.1.val*pre v)*(1-p.2.val*pre w) := by
    rw [argK,U,W,free_eq p.1.2 p.2.2,root,root,norm_comm p.2 p.1,pre,pre]
    field_simp
    unfold Stability.norm
    ring
  rw [← he,kernelK,U,W,free_eq p.1.2 p.2.2,div_div,div_eq_mul_inv]

theorem shrink_prod (F : Frame) (p : Pair) (v w : Point) :
    (∫ z, shrink p.1 z v*conj (shrink p.2 z w) ∂F.law) =
      ((kernel (X v) (X w)*kernelK (U p) (W p) (x v) (x w):ℝ):ℂ) := by
  have hh (a : Factor) (z : Node) (q : Point) :
      shrink a z q = (a.val:ℂ)*(atom z.1 (post q)*wave z.2.val (1-(1-a.val*pre q))) := by
    rw [shrink,lift,signal,sub_sub_cancel,wave_prod a.2.1 (pre_ok q).1]; ring
  have he (z : Node) : shrink p.1 z v * conj (shrink p.2 z w) =
      ((p.1.val:ℂ)*p.2.val) * ((atom z.1 (post v) * conj (atom z.1 (post w))) *
        (wave z.2.val (1-(1-p.1.val*pre v)) * conj (wave z.2.val (1-(1-p.2.val*pre w))))) := by
    rw [hh,hh,map_mul,map_mul,Complex.conj_ofReal]; ring
  simp_rw [he]
  rw [integral_const_mul,Frame.law,integral_prod_mul
    (fun s => atom s (post v)*conj (atom s (post w)))
    (fun t : Rear => wave t.val (1-(1-p.1.val*pre v))*conj (wave t.val (1-(1-p.2.val*pre w)))),
    post,post,(F.front (Xr v) (Xr w)).2,(F.rear (shift_ok _ _) (shift_ok _ _)).2,
    ← shift_kernel]
  push_cast
  ring

end ThreeSat.Polarized
