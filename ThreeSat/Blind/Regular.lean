module
public import ThreeSat.Blind.AtBlind
import all ThreeSat.Blind.AtBlind
@[expose] public section


/-! Compactness is needed only for a deterministic function of eight
real coordinates. In particular no topology on the space of channels is
required for the response bound. -/
open MeasureTheory Set Real Finset Filter ThreeSat.Stability ThreeSat.Info
open scoped NNReal Classical Topology
noncomputable section

namespace ThreeSat.Blind

open ThreeSat.Tree ThreeSat.Thin ThreeSat.Extremum


abbrev Place := ℝ × ℝ × Triple × Triple
def flat (t p : ℝ) (u : Triple) : Place := (t,p,u,u)
def atPlace (z : Place) := response z.1 z.2.1 z.2.2.1 z.2.2.2

def cropped (N : ℝ) : Set Triple :=
  Icc (0:ℝ) (1-N⁻¹) ×ˢ Icc N⁻¹ 1 ×ˢ Icc N⁻¹ 1

def error (u v : Triple) := (u.1-v.1)^2+(u.2.1-v.2.1)^2+(u.2.2-v.2.2)^2

theorem error_nn (u v : Triple) : 0 ≤ error u v := by
  unfold error; positivity

variable {u v : Triple} {t p N : ℝ}

theorem continuous_arg (j : Bool) (hu : u ∈ legalBox) (ht : t ∈ Icc (0:ℝ) 1) :
    ContinuousAt (fun z : ℝ × Triple => arg j z.2.2.1 z.2.2.2 (z.1*z.2.1)) (t,u) := by
  have hh := box_mem hu
  apply ContinuousAt.div
  · cases j <;> simp only [num,Bool.false_eq_true,↓reduceIte] <;> fun_prop
  · cases j <;> simp only [den,Bool.false_eq_true,↓reduceIte] <;> fun_prop
  exact (den_pos hh.2.1 hh.2.2 (prior_mul hu ht) hu.2.2.1 j).ne'

theorem continuous_pay (j : Bool) (hu : u ∈ legalBox) (ht : t ∈ Icc (0:ℝ) 1) :
    ContinuousAt (fun z : ℝ × Triple => h (arg j z.2.2.1 z.2.2.2 (z.1*z.2.1))) (t,u) := by
  have hh := box_mem hu
  have hw := continuous_arg j hu ht
  exact continuousAt_const.div
    ((continuousAt_const.sub hw).mul (continuousAt_const.sub (continuousAt_const.mul hw)))
    (back_pos (arg_ok hh.2.1 hh.2.2 (prior_mul hu ht) hu.2.2.1 j)).ne'

theorem continuous_branch (j : Bool) (hu : u ∈ legalBox)
    (ht : t ∈ Icc (0:ℝ) 1) (hp : p ∈ Icc (0:ℝ) 1) :
    ContinuousAt (fun z : Place => branch j z.1 z.2.1 z.2.2.1 z.2.2.2) (flat t p u) := by
  have hh := box_mem hu
  have hk := den_pos hh.2.1 hh.2.2 (prior_mul hu ht) hu.2.2.1 j
  have hl := den_pos hh.2.1 hh.2.2 (prior_mul hu hp) hu.2.2.1 j
  have h₁ := (continuous_pay j hu ht).comp (x := flat t p u)
    (show ContinuousAt (fun z : Place => (z.1,z.2.2.2)) (flat t p u) by fun_prop)
  have h₂ := (continuous_pay j hu hp).comp (x := flat t p u)
    (show ContinuousAt (fun z : Place => (z.2.1,z.2.2.1)) (flat t p u) by fun_prop)
  simp only [Function.comp_def] at h₁ h₂
  unfold branch
  apply ContinuousAt.mul (by fun_prop)
  apply ContinuousAt.mul
  · apply ContinuousAt.div
    · unfold mag
      apply ContinuousAt.div
      · cases j <;> simp only [det,Bool.false_eq_true,↓reduceIte] <;> fun_prop
      · cases j <;> simp only [den,Bool.false_eq_true,↓reduceIte] <;> fun_prop
      exact pow_ne_zero _ hk.ne'
    · cases j <;> simp only [den,Bool.false_eq_true,↓reduceIte] <;> fun_prop
    exact hl.ne'
  exact (((h₁.pow 3).mul h₂).sqrt.sqrt).add (continuousAt_const.mul h₁)

theorem continuous_flat (hu : u ∈ legalBox)
    (ht : t ∈ Icc (0:ℝ) 1) (hp : p ∈ Icc (0:ℝ) 1) : ContinuousAt atPlace (flat t p u) := by
  apply ((continuous_branch false hu ht hp).add (continuous_branch true hu ht hp)).mul
  unfold scale gm back
  fun_prop

theorem of_cropped (hN : 0 < N) (hu : u ∈ cropped N) : u ∈ legalBox :=
  ⟨⟨hu.1.1,lt_of_le_of_lt hu.1.2 (sub_lt_self _ (inv_pos.mpr hN))⟩,
    ⟨lt_of_lt_of_le (inv_pos.mpr hN) hu.2.1.1,hu.2.1.2⟩,
    ⟨lt_of_lt_of_le (inv_pos.mpr hN) hu.2.2.1,hu.2.2.2⟩⟩

theorem major_cropped (hN : 0 < N) (hu : u ∈ legalBox) (hm : major u ≤ N) : u ∈ cropped N := by
  have ha := (major_le_one hu).trans hm
  have hh : (1-u.1)⁻¹ ≤ N := by
    refine le_trans (le_mul_of_one_le_right (inv_nonneg.mpr (sub_nonneg.mpr hu.1.2.le)) ?_) hm
    exact le_add_of_le_of_nonneg ((one_le_inv₀ hu.2.1.1).mpr hu.2.1.2)
      (inv_nonneg.mpr hu.2.2.1.le)
  exact ⟨⟨hu.1.1,le_sub_comm.mpr ((inv_le_comm₀ hN (sub_pos.mpr hu.1.2)).mpr hh)⟩,
    ⟨(inv_le_comm₀ hN hu.2.1.1).mpr
      ((le_add_of_nonneg_right (inv_nonneg.mpr hu.2.2.1.le)).trans ha),hu.2.1.2⟩,
    ⟨(inv_le_comm₀ hN hu.2.2.1).mpr
      ((le_add_of_nonneg_left (inv_nonneg.mpr hu.2.1.1.le)).trans ha),hu.2.2.2⟩⟩

theorem response_uniform (hN : 0 < N) {ε : ℝ} (hε : 0 < ε) :
    ∃ δ > 0, ∀ {t p : ℝ} {u v : Triple}, t ∈ Icc (0:ℝ) 1 → p ∈ Icc (0:ℝ) 1 →
      u ∈ legalBox → major u ≤ N → error u v < δ →
      response t p u v ≤ response t p u u + ε := by
  let K := Icc (0:ℝ) 1 ×ˢ Icc (0:ℝ) 1 ×ˢ cropped N
  let f (z : ℝ × ℝ × Triple) : Place := flat z.1 z.2.1 z.2.2
  have hc : IsCompact K :=
    isCompact_Icc.prod (isCompact_Icc.prod
      (isCompact_Icc.prod (isCompact_Icc.prod isCompact_Icc)))
  have hw := hc.image (show Continuous f by unfold f flat; fun_prop)
  have hr : ∀ a ∈ f '' K, ContinuousAt atPlace a := by
    rintro _ ⟨z,hz,rfl⟩
    exact continuous_flat (of_cropped hN hz.2.2) hz.1 hz.2.1
  obtain ⟨d,hd,h⟩ := Metric.mem_uniformity_dist.mp
    (hw.uniformContinuousAt_of_continuousAt _ hr (Metric.uniformity_basis_dist.mem_of_mem hε))
  refine ⟨d^2,by positivity,?_⟩
  intro t p u v ht hp hu hm he
  have hx : flat t p u ∈ f '' K := ⟨(t,p,u),⟨ht,hp,major_cropped hN hu hm⟩,rfl⟩
  have hy : dist (flat t p u) (t,p,u,v) < d := by
    rw [flat,Prod.dist_eq,Prod.dist_eq (x := (p,u,u)),Prod.dist_eq (x := (u,u))]
    simp only [dist_self,max_lt_iff,hd,true_and,Prod.dist_eq,Real.dist_eq]
    unfold error at he
    have h₁ := sq_nonneg (u.1-v.1)
    have h₂ := sq_nonneg (u.2.1-v.2.1)
    have h₃ := sq_nonneg (u.2.2-v.2.2)
    exact ⟨abs_lt_of_sq_lt_sq (by linarith) hd.le,abs_lt_of_sq_lt_sq (by linarith) hd.le,
      abs_lt_of_sq_lt_sq (by linarith) hd.le⟩
  have he' : dist (response t p u u) (response t p u v) < ε := h hy hx
  rw [Real.dist_eq,abs_lt] at he'
  linarith only [he'.1]

end ThreeSat.Blind
