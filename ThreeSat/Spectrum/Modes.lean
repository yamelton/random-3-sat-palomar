module
public import ThreeSat.Spectrum.Regular
import all ThreeSat.Spectrum.Regular
@[expose] public section


/-! Real parts can be summed mode by mode. The singular mode must be
regularized before taking its integral. -/
open MeasureTheory Set Real Finset Filter ThreeSat.Stability ThreeSat.Info
open scoped ComplexConjugate NNReal Classical Topology
noncomputable section

namespace ThreeSat.Spectrum

open ThreeSat.Mellin


structure Modes (f : ℕ → ℝ → ℝ) (x : ℝ) : Prop where
  integ : ∀ n, Integrable (f n)
  sum : HasSum (fun n => ∫ t, f n t) x

namespace Modes
variable {f g : ℕ → ℝ → ℝ} {a b : ℝ}

theorem of_mean {s : ℕ → ℝ} (hm : ∀ n, Mean volume (f n) (s n)) (hs : HasSum s a) :
    Modes f a :=
  ⟨fun n => (hm n).integrable,hs.congr_fun fun n => (hm n).eq⟩

theorem sub (hf : Modes f a) (hg : Modes g b) :
    Modes (fun n t => f n t - g n t) (a-b) :=
  ⟨fun n => (hf.integ n).sub (hg.integ n), (hf.sum.sub hg.sum).congr_fun fun n =>
    (integral_sub (hf.integ n) (hg.integ n))⟩

theorem add (hf : Modes f a) (hg : Modes g b) :
    Modes (fun n t => f n t + g n t) (a+b) :=
  ⟨fun n => (hf.integ n).add (hg.integ n), (hf.sum.add hg.sum).congr_fun fun n =>
    (integral_add (hf.integ n) (hg.integ n))⟩

theorem scale (hf : Modes f a) (c : ℝ) :
    Modes (fun n t => c*f n t) (c*a) :=
  ⟨fun n => (hf.integ n).const_mul c, (hf.sum.mul_left c).congr_fun fun n =>
    (integral_const_mul c (f n))⟩

theorem congr (hf : Modes f a) (he : ∀ n t, f n t = g n t) (hab : a = b := by rfl) :
    Modes g b := hab ▸ (funext fun n => funext (he n)) ▸ hf

theorem splice {c : ℝ} (ha : Mean volume (f 0) a) (hb : Mean volume (f 1) b)
    (hc : Modes (fun n => f (n+2)) c) : Modes f (a+b+c) := by
  refine ⟨fun n => ?_,(hasSum_nat_add_iff' 2).mp ?_⟩
  · match n with
    | 0 => exact ha.integrable
    | 1 => exact hb.integrable
    | n+2 => exact hc.integ n
  · rw [sum_range_succ,sum_range_one,ha.eq,hb.eq,add_sub_cancel_left]
    exact hc.sum

end Modes

theorem cross_ok {a b : ℝ} (ha : a ∈ Ioc (0:ℝ) 1) (hb : b ∈ Ioc (0:ℝ) 1) :
    cross a b ∈ Ico (0:ℝ) 1 := by
  have hh := add_pos ha.1 hb.1
  exact ⟨(div_pos (mul_pos ha.1 hb.1) hh).le,
    (div_lt_one hh).mpr ((mul_le_of_le_one_right ha.1.le hb.2).trans_lt
      (lt_add_of_pos_right _ hb.1))⟩

theorem side_sum {a b : ℝ} (ha : a ∈ Ioc (0:ℝ) 1) (hb : b ∈ Ioc (0:ℝ) 1) :
    HasSum (side a b) ((a+b-a*b)⁻¹) := by
  have h := cross_ok ha hb
  have hh := (hasSum_geometric_of_lt_one h.1 h.2).div_const (a+b)
  convert! hh using 1
  rw [div_eq_mul_inv,← mul_inv,sub_mul,cross,div_mul_cancel₀ _ (add_pos ha.1 hb.1).ne',one_mul]

theorem regular_sum {a b : ℝ} (ha : a ∈ Ioc (0:ℝ) 1) (hb : b ∈ Ioc (0:ℝ) 1) :
    HasSum (regular a b) ((a+b)*(cross a b-ent (cross a b))) := by
  have hh := ent_sum (Ico_subset_Icc_self (cross_ok ha hb))
  simpa only [one_mul] using
    ((((weight_sum.mul_right (cross a b)).sub hh).mul_left (a+b)).congr_fun
      (g:=regular a b) (fun n => by unfold regular fee; ring))

end ThreeSat.Spectrum
