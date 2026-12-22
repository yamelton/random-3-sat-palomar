module
public import ThreeSat.Extremum.Close
import all ThreeSat.Extremum.Close
@[expose] public section


/-! The two sign fields before and after the observation.
The posterior on a zero-weight event may be set to zero. -/
open MeasureTheory Set Real Finset Filter ThreeSat.Stability ThreeSat.Info
open scoped NNReal Classical Topology
noncomputable section

namespace ThreeSat.Extremum

open ThreeSat.Tree ThreeSat.Thin


def normal (p : Pair) : ℝ := Stability.norm p.1 p.2
def Z (z : Duo) := 1-X z.1*X z.2
def z0 (z : Duo) := normal (pair z)
def bias (z : Duo) := Z z / z0 z
def y (z : Duo) := post z.1*X z.2 / Z z
def baseU (z : Duo) := U (pair z)

@[fun_prop] theorem normal_m : Measurable normal := by unfold normal Stability.norm; fun_prop
@[fun_prop] theorem Z_m : Measurable Z := by unfold Z; fun_prop
@[fun_prop] theorem z0_m : Measurable z0 := by unfold z0; fun_prop
@[fun_prop] theorem bias_m : Measurable bias := by unfold bias; fun_prop
@[fun_prop] theorem y_m : Measurable y := by unfold y; fun_prop
@[fun_prop] theorem baseU_m : Measurable baseU := U_measurable.comp pair_m

theorem normal_pos (p : Pair) : 0 < normal p := Stability.norm_pos p.1.2 p.2.2
theorem Z_nn (z : Duo) : 0 ≤ Z z :=
  sub_nonneg.mpr (mul_le_one₀ (Xr _).2 (Xr _).1 (Xr _).2)
theorem z0_pos (z : Duo) : 0 < z0 z := normal_pos _
theorem bias_nn (z : Duo) : 0 ≤ bias z := div_nonneg (Z_nn z) (z0_pos z).le
theorem baseU_ok (z : Duo) : baseU z ∈ Ico (0:ℝ) 1 := (legal _).first
theorem y_ok (z : Duo) : y z ∈ Icc (0:ℝ) 1 := by
  refine ⟨div_nonneg (mul_nonneg (post_ok _).1 (Xr _).1) (Z_nn z),?_⟩
  rcases (Z_nn z).eq_or_lt with h|h
  · rw [y,← h,div_zero]; exact zero_le_one
  apply (div_le_one h).mpr
  unfold post Z
  linarith only [(Xr z.2).2]

theorem z0_eq (z : Duo) : z0 z = 1-x z.1*x z.2 := by
  unfold z0 pair normal liftPre pre Stability.norm
  dsimp; ring

theorem baseU_eq (z : Duo) : baseU z = pre z.1*x z.2/z0 z := by
  change pre z.1*(1-pre z.2)/z0 z = _
  simp only [pre,sub_sub_cancel]

theorem Z_y (z : Duo) : Z z * y z = post z.1*X z.2 := by
  rcases (Z_nn z).eq_or_lt with h|h
  · rw [← h,zero_mul]
    refine le_antisymm (mul_nonneg (post_ok z.1).1 (Xr z.2).1) ?_
    unfold post
    unfold Z at h
    linarith only [h,(Xr z.2).2]
  rw [y,mul_div_cancel₀ _ h.ne']

def output (z : Duo) : Point := (message (pair z),⟨y z,y_ok z⟩)
@[fun_prop] theorem output_m : Measurable output := by
  exact (message_measurable.comp pair_m).prodMk (y_m.subtype_mk)

variable {E : Experiment}

theorem int_normal (E : Experiment) : Integrable (fun z => (z0 z)⁻¹) (E.law.prod E.law) := by
  refine (E.finite.comp_fst E.law).mono' (Measurable.aestronglyMeasurable (by fun_prop)) (ae_of_all _ fun z => ?_)
  rw [Real.norm_eq_abs,abs_of_nonneg (inv_nonneg.mpr (z0_pos _).le),xGap,z0_eq]
  rw [← one_div,← one_div]
  exact one_div_le_one_div_of_le (xp _)
    (sub_le_sub_left (mul_le_of_le_one_right (xr _).1 (xr _).2.le) _)

theorem int_ordinary (E : Experiment) (k : ℕ) :
    Integrable (fun z => baseU z ^ k / z0 z) (E.law.prod E.law) := by
  refine (int_normal E).mono' (Measurable.aestronglyMeasurable (by fun_prop)) (ae_of_all _ fun z => ?_)
  rw [Real.norm_eq_abs,abs_of_nonneg (div_nonneg (pow_nonneg (baseU_ok _).1 _) (z0_pos _).le),
    div_eq_mul_inv]
  exact mul_le_of_le_one_left (inv_nonneg.mpr (z0_pos _).le)
    (pow_le_one₀ (baseU_ok _).1 (baseU_ok _).2.le)

theorem shift (h : E.Calibrated) (k : ℕ) :
    Mean (E.law.prod E.law)
      (fun z => (Z z-z0 z) * (baseU z ^ k / z0 z)) 0 := by
  apply duo_test (g := fun w => U w ^ k / normal w) (Z_m.sub z0_m) _
    _ (by fun_prop) (int_ordinary E k)
  · intro z
    rw [Pi.sub_apply,z0_eq]
    linarith only [Z_nn z,mul_nonneg (xr z.1).1 (xr z.2).1]
  · intro i j
    refine (((E.b_mean (i+1)).prod (E.b_mean (j+1))).sub
      ((E.c_mean 1 i).prod (E.c_mean 1 j))).congr ?_ ?_
    · intro z
      rw [Pi.sub_apply,z0_eq,Z,Info.mixed,Info.mixed,pow_succ,pow_succ]
      ring
    · rw [h,h,sub_self]

theorem update_shift (h : E.Calibrated) (k : ℕ) :
    Mean (E.law.prod E.law)
      (fun z => (Z z*y z-z0 z*baseU z) * (baseU z ^ k / z0 z)) 0 := by
  have he : Mean (E.law.prod E.law)
      (fun z => (X z.2-x z.2) * (baseU z ^ k / z0 z)) 0 := by
    apply duo_test (g := fun w => U w ^ k / normal w) (by fun_prop) _
      _ (by fun_prop) (int_ordinary E k)
    · intro z
      linarith only [(Xr z.2).1,(xr z.2).2]
    · intro i j
      refine ((E.b_mean i).prod (Experiment.orthogonal h j)).congr ?_ (mul_zero _)
      intro z; ring
  refine (he.add (shift h k)).congr ?_ (by ring)
  intro z
  rw [Z_y,baseU_eq,mul_div_cancel₀ _ (z0_pos z).ne',z0_eq,Z,pre,post]
  ring

end ThreeSat.Extremum
