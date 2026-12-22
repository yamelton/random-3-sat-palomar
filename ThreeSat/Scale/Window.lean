module
public import ThreeSat.Scale.Factorial
import all ThreeSat.Scale.Factorial
@[expose] public section


/-!
For m⁸ independent clocks we retain deviations at most m⁷. The discarded
probability is O(m⁻¹²), so even a quadratic bound on the generator is
harmless after normalization.
-/

open Filter Finset ThreeSat.Discrete Real ThreeSat.Matching
open scoped Classical Topology
noncomputable section

namespace ThreeSat.Scale
variable {α ι : Type*} {l : Filter α} {L f v : α → ℝ} {a : ℝ}

theorem Near.of_dom (hv : Near l L v 0) (h : ∀ᶠ i in l, |f i - a| ≤ v i) :
    Near l L f a := by
  constructor
  · rw [← tendsto_sub_nhds_zero_iff]
    exact squeeze_zero_norm' (by simpa only [Real.norm_eq_abs] using h) hv.lim
  · have H := hv.rate.abs
    simp only [sub_zero,abs_zero,abs_mul] at H
    apply squeeze_zero_norm' _ H
    filter_upwards [h] with i hi
    rw [Real.norm_eq_abs,abs_mul]
    exact mul_le_mul_of_nonneg_left (hi.trans (le_abs_self _)) (abs_nonneg _)

theorem Near.zero_dom (hv : Near l L v 0) (h : ∀ᶠ i in l, |f i| ≤ v i) :
    Near l L f 0 := Near.of_dom hv (by simpa only [sub_zero] using h)

theorem Near.plus {g : α → ℝ} (hf : Near l L f 0) (hg : Near l L g 0) :
    Near l L (fun x => f x + g x) 0 :=
  by simpa only [zero_add] using hf.add hg

theorem Near.scale (c : ℝ) (hf : Near l L f 0) :
    Near l L (fun x => c * f x) 0 :=
  by simpa only [mul_zero] using (Near.const c).mul hf

def amp (m : ℕ) := log m

theorem clock_top : Tendsto (fun m : ℕ => (m:ℝ)) atTop atTop :=
  tendsto_natCast_atTop_iff.mpr tendsto_id

theorem amp_top : Tendsto amp atTop atTop :=
  tendsto_log_atTop.comp clock_top

theorem power_top {k : ℕ} (hk : k ≠ 0) :
    Tendsto (fun m : ℕ => (m:ℝ)^k) atTop atTop :=
  (tendsto_pow_atTop hk).comp clock_top

theorem inv_power {k : ℕ} (hk : k ≠ 0) (c : ℝ) :
    Near atTop amp (fun m : ℕ => c / (m:ℝ)^k) 0 := by
  have H := ((isLittleO_log_rpow_atTop (show 0 < (k:ℝ) from by positivity)).tendsto_div_nhds_zero.comp
    clock_top).mul_const c
  rw [zero_mul] at H
  refine ⟨(power_top hk).const_div_atTop c,H.congr ?_⟩
  intro m
  simp only [Function.comp_apply,Real.rpow_natCast,amp]
  ring

structure Window (ι : Type*) where
  target : ι → ℝ
  active : ∀ i, target i ∈ Set.Ioo (0:ℝ) 1
  base : ℝ
  hbase : 0 < base
  time : ℕ → ℝ
  ramp : ∀ m, time m ∈ Set.Icc base 1

namespace Window
variable (W : Window ι)

def p (m : ℕ) := along W.target (W.time m)
def N (m : ℕ) := (m:ℝ)^8 * W.time m
def keep (m : ℕ) := Good (m^8) (W.p m) ((m:ℝ)^7)
def region := across atTop W.keep

theorem pos (m : ℕ) : 0 < W.time m := W.hbase.trans_le (W.ramp m).1

theorem valid (m : ℕ) : Scale.valid (W.p m) :=
  valid_along (fun i => Set.Ioo_subset_Icc_self (W.active i)) ⟨(W.pos _).le,(W.ramp _).2⟩

theorem Nlo (m : ℕ) : (m:ℝ)^8 * W.base ≤ W.N m :=
  mul_le_mul_of_nonneg_left (W.ramp m).1 (by positivity)

theorem Nhi (m : ℕ) : W.N m ≤ (m:ℝ)^8 :=
  mul_le_of_le_one_right (by positivity) (W.ramp m).2

theorem size : Size atTop amp W.N := by
  have h := W.hbase
  refine ⟨tendsto_atTop_mono W.Nlo ((power_top (by decide : 8 ≠ 0)).atTop_mul_const h),?_⟩
  have H := (inv_power (by decide : 8 ≠ 0) (1/W.base)).rate
  apply squeeze_zero_norm' _ H
  filter_upwards [amp_top.eventually (eventually_gt_atTop 0),
    clock_top.eventually (eventually_gt_atTop 0)] with m hm hm'
  simp only [Real.norm_eq_abs,abs_of_pos (div_pos hm (lt_of_lt_of_le (by positivity) (W.Nlo m))),
    sub_zero]
  rw [show amp m * (1 / W.base / (m:ℝ)^8) = amp m / ((m:ℝ)^8 * W.base) by ring]
  exact div_le_div_of_nonneg_left hm.le (by positivity) (W.Nlo _)

theorem left : Tendsto Prod.fst W.region atTop := across_left _ _

theorem mem : ∀ᶠ z in W.region, W.keep z.1 z.2 := across_mem _ _

theorem sizes : Size W.region (amp ∘ Prod.fst) (W.N ∘ Prod.fst) :=
  ⟨W.size.top.comp W.left,W.size.rate.comp W.left⟩

theorem fast : Fast W.region (amp ∘ Prod.fst) (W.N ∘ Prod.fst) Prod.snd W.target := by
  intro i
  have h := W.hbase
  apply Near.of_dom ((inv_power (by decide : 1 ≠ 0) (1/W.base)).comp W.left)
  filter_upwards [W.mem,W.left.eventually (eventually_gt_atTop 0)] with z hz hm
  obtain ⟨m,x⟩ := z
  change 0 < m at hm
  have hp := W.pos m
  have ht : 0 < W.N m := by unfold N; positivity
  have he := hz i
  change |(x i:ℝ)/W.N m - W.target i| ≤ 1/W.base / (m:ℝ)^1
  rw [div_sub' ht.ne',abs_div,abs_of_pos ht,pow_one]
  have hw : |(x i:ℝ) - W.N m * W.target i| ≤ (m:ℝ)^7 := by
    simpa only [N,fluct,Nat.cast_pow,p,along,mul_assoc] using he
  exact (div_le_div_of_nonneg_right hw ht.le).trans
    ((div_le_div_of_nonneg_left (by positivity) (by positivity) (W.Nlo m)).trans_eq (by field_simp))

variable [Fintype ι]
def weights (m : ℕ) := profile (m^8) (W.p m)
def bad (m : ℕ) := (W.weights m).mass fun x => ¬W.keep m x

theorem bad_le {m : ℕ} (hm : 0 < m) :
    W.bad m ≤ (Fintype.card ι:ℝ)*8/(m:ℝ)^12 := by
  refine (bad_fourth (W.valid m) (m^8) (show (0:ℝ) < (m:ℝ)^7 by positivity)).trans_eq ?_
  push_cast
  field_simp

theorem bad_small :
    Near atTop amp (fun m => (m:ℝ)^8 * W.bad m) 0 := by
  apply Near.zero_dom (inv_power (by decide : 4 ≠ 0) (Fintype.card ι * 8))
  filter_upwards [eventually_gt_atTop 0] with m hm
  have hp : 0 ≤ W.bad m := Law.mass_nn _ _
  rw [abs_of_nonneg (by positivity)]
  exact (mul_le_mul_of_nonneg_left (W.bad_le hm) (by positivity)).trans_eq (by field_simp)

end Window
end ThreeSat.Scale
