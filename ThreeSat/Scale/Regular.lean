module
public import ThreeSat.Scale.Window
import all ThreeSat.Scale.Window
@[expose] public section


/-! The biased weights after normalization and every fixed bounded shift
have vanishing logarithmically weighted errors. -/

open Filter Finset ThreeSat.Discrete Real ThreeSat.Matching
open scoped Classical Topology
noncomputable section

namespace ThreeSat.Scale
variable {α ι : Type*} {l : Filter α} {L f : α → ℝ} {a : ℝ}

theorem Near.distance (h : Near l L f a) :
    Near l L (fun x => |f x - a|) 0 := by
  refine ⟨by simpa using (h.lim.sub_const a).abs,?_⟩
  have H := h.rate.abs
  rw [abs_zero] at H
  exact squeeze_zero_norm' (Eventually.of_forall fun x => by
    simp only [sub_zero,Real.norm_eq_abs,abs_mul,abs_abs,le_refl]) H

theorem Near.flip (h : Near l L f a) :
    Near l L (fun x => -f x) (-a) :=
  by simpa only [zero_sub] using (Near.const 0).sub h

theorem Near.shift_zero (h : Near l L f a) :
    Near l L (fun x => f x - a) 0 :=
  by simpa only [sub_self] using h.sub (Near.const a)

theorem Near.unshift (h : Near l L (fun x => f x - a) 0) : Near l L f a :=
  by simpa only [zero_add,sub_add_cancel] using h.add (Near.const a)

theorem Near.total {v : ι → α → ℝ} (s : Finset ι) (hv : ∀ i ∈ s, Near l L (v i) 0) :
    Near l L (fun x => ∑ i ∈ s, v i x) 0 :=
  by simpa only [sum_const_zero] using Near.sum (a := fun _ => 0) s hv

theorem Near.zero_rate (h : Near l L f 0) : Tendsto (fun n => L n * f n) l (𝓝 0) :=
  by simpa only [sub_zero] using h.rate

theorem Near.clip {g : α → ℝ} (h : Near l L f 0) (hn : ∀ᶠ i in l, 0 ≤ g i)
    (hu : ∀ᶠ i in l, g i ≤ f i) : Near l L g 0 := by
  apply Near.zero_dom h
  filter_upwards [hn,hu] with i hi hu'
  rwa [abs_of_nonneg hi]

namespace Window
variable (W : Window ι) [Fintype ι]

theorem rare : Near atTop amp W.bad 0 := by
  apply Near.zero_dom (inv_power (by decide : 12 ≠ 0) (Fintype.card ι * 8))
  filter_upwards [eventually_gt_atTop 0] with m hm
  rw [abs_of_nonneg (show 0 ≤ W.bad m from Law.mass_nn _ _)]
  exact W.bad_le hm

theorem shift_single (i : ι) :
    Near atTop amp (fun m => (W.weights m).tv ((W.weights m).map (dec i))) 0 := by
  let c := W.base * W.target i * (1-W.target i)
  have hc : 0 < c := mul_pos (mul_pos W.hbase (W.active i).1) (sub_pos.mpr (W.active i).2)
  apply (inv_power (by decide : 4 ≠ 0) (1/c)).clip
    (Eventually.of_forall fun _ => (Law.tv_range _ _).1)
  filter_upwards [eventually_gt_atTop 0] with m hm
  have hp := W.valid m i
  have ht := single_shift (W.valid m) (m^8) i
  have hw : (m:ℝ)^8 * c ≤ ((m^8 : ℕ):ℝ)*W.p m i*(1-W.p m i) := by
    rw [Nat.cast_pow,mul_assoc]
    refine mul_le_mul_of_nonneg_left (mul_le_mul ?_ ?_ (sub_nonneg.mpr (W.active i).2.le)
      hp.1) (by positivity)
    · exact mul_le_mul_of_nonneg_right (W.ramp m).1 (W.active i).1.le
    · exact sub_le_sub_left (mul_le_of_le_one_left (W.active i).1.le (W.ramp m).2) _
  have hu := (mul_le_mul_of_nonneg_right hw (Law.tv_range _ _).1).trans ht
  have he : √((m^8:ℕ):ℝ) = (m:ℝ)^4 := by
    rw [Nat.cast_pow,show (m:ℝ)^8 = ((m:ℝ)^4)^2 by ring,Real.sqrt_sq (by positivity)]
  rw [he,mul_comm] at hu
  exact ((le_div_iff₀ (by positivity)).mpr hu).trans_eq (by field_simp)

theorem shift (d : Vec ι) :
    Near atTop amp (fun m => (W.weights m).tv ((W.weights m).map (move d))) 0 := by
  have H := Near.total univ (fun i (_ : i ∈ (univ : Finset ι)) => W.shift_single i)
  apply (H.scale (length d)).clip (Eventually.of_forall fun _ => (Law.tv_range _ _).1)
  exact Eventually.of_forall fun m => multi_shift _ (fun i =>
    single_le_sum (f := fun i => (W.weights m).tv ((W.weights m).map (dec i)))
    (fun _ _ => (Law.tv_range _ _).1) (mem_univ i)) _

theorem near_mean {g : ℕ → Vec ι → ℝ} {c : ℝ}
    (hu : Near W.region (amp ∘ Prod.fst) (fun z => g z.1 z.2) 0)
    (hb : ∀ᶠ m in atTop, ∀ x, 0 < (W.weights m).atom x → ¬ W.keep m x → |g m x| ≤ c) :
    Near atTop amp (fun m => (W.weights m).E (g m)) 0 := by
  refine ⟨tendsto_mean_cut hu.lim hb (W.rare.scale c).lim,?_⟩
  simp only [sub_zero,← Law.E_scale]
  apply tendsto_mean_cut (G := W.keep) (r := fun m => c * (amp m)) hu.zero_rate
  · filter_upwards [hb,amp_top.eventually (eventually_ge_atTop 0)] with m h hm x hx hg
    rw [abs_mul,abs_of_nonneg hm,mul_comm c]
    exact mul_le_mul_of_nonneg_left (h _ hx hg) hm
  · simp only [mul_assoc]
    simpa only [mul_zero] using! W.rare.zero_rate.const_mul c

def close (k : ℕ → Vec ι → ℝ) (c : ℝ) :=
  Near W.region (amp ∘ Prod.fst) (fun z => k z.1 z.2 / W.N z.1) c ∧
  ∀ᶠ m in atTop, ∀ x, ¬ W.keep m x → k m x = 0

theorem deviation {k : ℕ → Vec ι → ℝ} {c : ℝ} (h : W.close k c) :
    Near atTop amp (fun m => (W.weights m).E (fun x => |k m x / W.N m - c|)) 0 := by
  apply W.near_mean (c := |c|) h.1.distance
  filter_upwards [h.2] with m hm x _ hx
  simp [hm x hx]

theorem mean {k : ℕ → Vec ι → ℝ} {c : ℝ} (h : W.close k c) :
    Near atTop amp (fun m => (W.weights m).E (k m) / W.N m) c := by
  apply Near.unshift
  apply Near.zero_dom (W.deviation h)
  exact Eventually.of_forall fun m => by
    simpa using ((W.weights m).E_abs (fun x => k m x / W.N m - c))

end Window
end ThreeSat.Scale
