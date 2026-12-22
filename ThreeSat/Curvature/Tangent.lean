module
public import ThreeSat.Analytic.Amplitude
import all ThreeSat.Analytic.Amplitude
@[expose] public section


/-! A scalar comparison of Jensen remainders. The derivative
at the right endpoint is allowed to be one-sided. -/
open MeasureTheory Set Real Finset Filter ThreeSat.Stability ThreeSat.Info
open scoped ComplexConjugate NNReal Classical Topology
noncomputable section

namespace ThreeSat.Curvature

open ThreeSat.Tree ThreeSat.Thin ThreeSat.Extremum ThreeSat.Mellin

open ThreeSat.Polarized

open ThreeSat.Coordinate ThreeSat.Analytic
open Complex (I)

def loss (q v p : ℝ) := p^q + q*p^(q-1)*(v-p) - v^q

variable {f g h : ℝ → ℝ} {a b p v q : ℝ}

theorem above (hf : ContinuousOn f (Icc (0:ℝ) 1))
    (hg : ∀ t ∈ Ioc (0:ℝ) 1, HasDerivAt f (g t) t)
    (hh : ∀ t ∈ Ioo (0:ℝ) 1, HasDerivAt g (h t) t)
    (hn : ∀ t ∈ Ioo (0:ℝ) 1, 0 ≤ h t)
    (hp : p ∈ Ioc (0:ℝ) 1) (hv : v ∈ Icc (0:ℝ) 1) :
    f p + g p*(v-p) ≤ f v := by
  have hc : ConvexOn ℝ (Icc (0:ℝ) 1) f := by
    refine convexOn_of_hasDerivWithinAt2_nonneg (f':=g) (f'':=h) (convex_Icc _ _) hf ?_ ?_ ?_
    · rw [interior_Icc]
      exact fun t ht => (hg t (Ioo_subset_Ioc_self ht)).hasDerivWithinAt
    · rw [interior_Icc]
      exact fun t ht => (hh t ht).hasDerivWithinAt
    rw [interior_Icc]; exact hn
  rcases lt_trichotomy v p with h'|h'|h'
  · have hs := hc.slope_le_of_hasDerivWithinAt hv (Ioc_subset_Icc_self hp) h'
      (hg _ hp).hasDerivWithinAt
    rw [slope_def_field,div_le_iff₀ (sub_pos.mpr h')] at hs
    linarith only [hs]
  · subst v; simp
  have hs := hc.le_slope_of_hasDerivWithinAt (Ioc_subset_Icc_self hp) hv h'
    (hg _ hp).hasDerivWithinAt
  rw [slope_def_field,le_div_iff₀ (sub_pos.mpr h')] at hs
  linarith only [hs]

theorem below (hf : ContinuousOn f (Icc (0:ℝ) 1))
    (hg : ∀ t ∈ Ioc (0:ℝ) 1, HasDerivAt f (g t) t)
    (hh : ∀ t ∈ Ioo (0:ℝ) 1, HasDerivAt g (h t) t)
    (hq : 0 < q)
    (hn : ∀ t ∈ Ioo (0:ℝ) 1, h t ≤ a*q*(1-q)*t^(q-2))
    (hp : p ∈ Ioc (0:ℝ) 1) (hv : v ∈ Icc (0:ℝ) 1) :
    f v - f p - g p*(v-p) ≤ a*loss q v p := by
  let F (t : ℝ) := -(a*t^q)-f t
  let G (t : ℝ) := -(a*(q*t^(q-1)))-g t
  let H (t : ℝ) := -(a*(q*((q-1)*t^(q-1-1))))-h t
  have hc : ContinuousOn F (Icc (0:ℝ) 1) :=
    ((continuous_const.mul (continuous_rpow_const hq.le)).neg.continuousOn).sub hf
  have h1 (t : ℝ) (ht : t ∈ Ioc (0:ℝ) 1) : HasDerivAt F (G t) t :=
    ((Real.hasDerivAt_rpow_const (p:=q) (Or.inl ht.1.ne')).const_mul a).neg.sub (hg _ ht)
  have h2 (t : ℝ) (ht : t ∈ Ioo (0:ℝ) 1) : HasDerivAt G (H t) t :=
    (((Real.hasDerivAt_rpow_const (p:=q-1) (Or.inl ht.1.ne')).const_mul q).const_mul a).neg.sub
      (hh _ ht)
  have h3 (t : ℝ) (ht : t ∈ Ioo (0:ℝ) 1) : 0 ≤ H t := by
    unfold H
    rw [show q-1-1=q-2 by ring]
    linarith only [hn _ ht]
  have hw := above hc h1 h2 h3 hp hv
  unfold loss
  unfold F G at hw
  linarith only [hw]

theorem loss_nonneg (hq : 0 < q) (hu : q ≤ 1) (hp : p ∈ Ioc (0:ℝ) 1)
    (hv : v ∈ Icc (0:ℝ) 1) : 0 ≤ loss q v p := by
  have hh := below (f:=fun _ => 0) (g:=fun _ => 0) (h:=fun _ => 0)
    continuousOn_const (fun _ _ => hasDerivAt_const _ _) (fun _ _ => hasDerivAt_const _ _) hq
    (a:=1) (fun t ht => mul_nonneg (mul_nonneg (by positivity) (sub_nonneg.mpr hu))
      (Real.rpow_nonneg ht.1.le _)) hp hv
  simpa only [zero_mul,sub_zero,one_mul] using hh

theorem loss_norm (q v : ℝ) (hp : 0 < p) (hv : 0 ≤ v) :
    loss q v p = p^q*(1+q*(v/p-1)-(v/p)^q) := by
  rw [loss,Real.div_rpow hv hp.le,Real.rpow_sub hp,Real.rpow_one]
  have hn := (Real.rpow_pos_of_pos hp q).ne'
  field_simp

theorem root_ratio {t : ℝ} (ht : 0 ≤ t) :
    1+(1/2)*(t-1)-t^((1:ℝ)/2) ≤ (3/2)*(1+ζ*(t-1)-t^ζ) := by
  let z := t^((1:ℝ)/6)
  have hn : 0 ≤ z := Real.rpow_nonneg ht _
  have he : z^3 = t^((1:ℝ)/2) := by unfold z; rw [← Real.rpow_mul_natCast ht]; norm_num
  have hh : z^4 = t^ζ := by unfold z ζ; rw [← Real.rpow_mul_natCast ht]; norm_num
  have hw : z^6 = t := by unfold z; rw [← Real.rpow_mul_natCast ht]; norm_num
  linarith only [mul_nonneg (mul_nonneg (pow_nonneg hn 3) (sq_nonneg (z-1)))
    (show 0 ≤ z+2 by positivity),hw,he,hh,
    show ζ*(t-1)=2/3*(t-1) by rfl]

end ThreeSat.Curvature
