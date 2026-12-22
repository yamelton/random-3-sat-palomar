module
public import ThreeSat.Scale.Regular
import all ThreeSat.Scale.Regular
@[expose] public section


/-! Asymptotic linearization with size dependent pinned entropies. -/

open Filter Finset ThreeSat.Discrete Real ThreeSat.Matching
open scoped Classical Topology
noncomputable section

namespace ThreeSat.Scale.Window

variable {ι J : Type*} (W : Window ι) {k h : ℕ → Vec ι → ℝ} {a : ℝ} {d : Vec ι} {i : ι}

/-- Every fixed translation obeys the single-edge estimate on the window. -/
def tame (h : ℕ → Vec ι → ℝ) (i : ι) :=
  ∃ C : ℝ, 0 ≤ C ∧ ∀ u : Vec ι, ∀ᶠ z in W.region,
    |Δ i (h z.1) (move u z.2)| ≤ C * amp z.1

def bounded (h : ℕ → Vec ι → ℝ) :=
  ∃ C : ℝ, 0 ≤ C ∧ ∀ᶠ m in atTop, ∀ x, |h m x| ≤ C * (m:ℝ)^8

variable [Fintype ι]

theorem translated (hk : W.close k a) (hh : W.tame h i) (d : Vec ι) :
    Tendsto (fun m => (W.weights m).E (fun x =>
      k m x / W.N m * (Δ i (h m) (move d x) - Δ i (h m) x))) atTop (𝓝 0) := by
  obtain ⟨C,hC,H⟩ := hh
  have H' := ((W.deviation hk).plus ((W.shift d).scale |a|)).zero_rate.const_mul (2*C)
  rw [mul_zero] at H'
  apply squeeze_zero_norm' _ H'
  filter_upwards [hk.2,eventually_across.mp (H d),eventually_across.mp (H 0),
    amp_top.eventually (eventually_ge_atTop 0)] with m h₀ h₁ h₂ hm
  let f := Δ i (h m)
  let L := C * amp m
  have he := weighted_shift (P := W.weights m) (show 0 ≤ L by unfold L; positivity)
    (fun x => trim_range (show 0 ≤ L by unfold L; positivity) (f x))
    (d := d) le_rfl (fun x => k m x / W.N m) a
  rw [Real.norm_eq_abs,← mul_assoc, mul_assoc 2 C (amp m)]
  refine le_trans (le_of_eq (congrArg abs ?_)) he
  apply Law.E_congr_pos
  intro x _
  by_cases hx : W.keep m x
  · have hs : |f x| ≤ L := by simpa only [move,tsub_zero] using h₂ x hx
    simp only [trim_eq hs,trim_eq (show |f (move d x)| ≤ L from h₁ _ hx), f]
  · simp [h₀ _ hx]

theorem residual (hk : W.close k a)
    (hh : ∀ j, 0 < d j → W.tame h j) (i : ι) :
    Tendsto (fun m => (W.weights m).E (fun x => k m x / W.N m * err (h m) i d x))
      atTop (𝓝 0) := by
  refine @WellFounded.induction (Vec ι) (fun u d => length u < length d)
    (measure length).wf (fun u => (∀ j, 0 < u j → W.tame h j) →
      Tendsto (fun m => (W.weights m).E (fun x => k m x / W.N m * err (h m) i u x))
        atTop (𝓝 0)) d ?_ hh
  intro u ih hu
  by_cases hz : length u = 0
  · rw [length_zero.mp hz]
    simpa only [err_zero,mul_zero,Law.E_const] using (tendsto_const_nhds (x := (0:ℝ)) (f := atTop))
  obtain ⟨j,v,rfl⟩ := split_step hz
  have hv : v ≤ inc j v := le_self_add
  have he := ih v (show length v < length (inc j v) by rw [length_inc]; omega)
    (fun t ht => hu t (ht.trans_le (hv t)))
  have H := he.add (W.translated hk (hu j (by simp)) (inc i v))
  simpa only [err_succ,mul_add,Law.E_add,zero_add] using H

theorem bad_error (hh : bounded h) (g : ℕ → Vec ι → ℝ)
    (he : ∀ᶠ m in atTop, ∀ x, g m x = if W.keep m x then 0 else generator (h m) x) :
    Tendsto (fun m => (W.weights m).E (g m) / W.N m) atTop (𝓝 0) := by
  obtain ⟨C,hC,H⟩ := hh
  have h₀ := W.hbase
  have hs := (W.bad_small.scale (Fintype.card ι * (2*C) / W.base)).lim
  apply squeeze_zero_norm' _ hs
  filter_upwards [H,he,eventually_gt_atTop 0] with m hm h₁ hm'
  have hn := lt_of_lt_of_le (by positivity) (W.Nlo m)
  let D := (Fintype.card ι:ℝ) * ((m:ℝ)^8 * (2 * (C * (m:ℝ)^8)))
  have h₂ : (W.weights m).E (fun x => |g m x|) ≤ D * W.bad m := by
    rw [bad,Law.mass,← Law.E_scale]
    apply Law.E_mono_pos
    intro x hx
    by_cases hw : W.keep m x
    · simp [h₁,hw]
    rw [h₁,if_neg hw,ind_true hw,mul_one]
    rw [abs_le]
    have hi := bad_bound (N := m^8) (v := W.p m) (by positivity) hm x hx
    have hj := bad_bound (N := m^8) (v := W.p m) (h := fun y => -h m y)
      (H := C * (m:ℝ)^8) (by positivity) (by simpa using hm) x hx
    have hs : generator (fun y => -h m y) x = -generator (h m) x := by
      rw [generator,generator,← sum_neg_distrib]
      apply sum_congr rfl
      intro i _
      unfold part Δ
      ring
    rw [hs,Nat.cast_pow] at hj
    rw [Nat.cast_pow] at hi
    exact ⟨neg_le.mp hj,hi⟩
  rw [Real.norm_eq_abs,abs_div,abs_of_pos hn]
  have hw : 0 ≤ W.bad m := Law.mass_nn _ _
  refine (div_le_div_of_nonneg_right (((W.weights m).E_abs _).trans h₂) hn.le).trans ?_
  exact (div_le_div_of_nonneg_left (by unfold D; positivity) (by positivity) (W.Nlo m)).trans_eq
    (by unfold D; field_simp)

variable [Fintype J]

theorem linearize (hh : bounded h) (p : J → ι) (d : J → Vec ι)
    (k : ℕ → J → Vec ι → ℝ) (c : J → ℝ)
    (hk : ∀ j, W.close (fun m => k m j) (c j))
    (ht : ∀ j i, 0 < d j i → W.tame h i)
    (hb : ∀ᶠ z in W.region, balanced (k z.1) p d z.2) :
    Tendsto (fun m => ((W.weights m).E (generator (h m)) -
      (W.weights m).E (bundle (k m) p d (h m))) / W.N m) atTop (𝓝 0) := by
  let g (m : ℕ) (x : Vec ι) := generator (h m) x - ∑ j, k m j x * linear (h m) (p j) (d j) x
  have he : ∀ᶠ m in atTop, ∀ x, g m x = if W.keep m x then 0 else generator (h m) x := by
    filter_upwards [eventually_across.mp hb,eventually_all.mpr (fun j => (hk j).2)]
      with m hm hm' x
    unfold g
    by_cases hx : W.keep m x
    · rw [regroup (hm _ hx),if_pos hx,sub_self]
    · simp [hm' _ x hx,hx]
  have H := (W.bad_error hh g he).sub (tendsto_finset_sum univ (fun j _ =>
    W.residual (hk j) (ht j) (p j)))
  rw [sum_const_zero,sub_zero] at H
  refine H.congr fun m => ?_
  rw [← Law.E_sum,← Law.E_div,← Law.E_sub,← Law.E_sub,← Law.E_div]
  apply Law.E_congr
  intro x
  simp only [g,bundle,err,mul_sub,sum_sub_distrib,← sum_div,div_mul_eq_mul_div]
  ring

end ThreeSat.Scale.Window
