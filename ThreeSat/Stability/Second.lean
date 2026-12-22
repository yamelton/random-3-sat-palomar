module
public import ThreeSat.Stability.Averages
import all ThreeSat.Stability.Averages
public import ThreeSat.MeanSeries
import all ThreeSat.MeanSeries
@[expose] public section


open MeasureTheory Set
noncomputable section

namespace ThreeSat.Stability

abbrev Joint := Msg × Pair

def jGain (u w v t : ℝ) :=
  v*free u w/(1-w*(t*v))*g (inc u w (t*v))

def slope (t : ℝ) := t*(1-a)/(1-a*t)

theorem chord (z t : ℝ) (hz : z ∈ Ico (0:ℝ) 1) (ht : t ∈ Icc (0:ℝ) 1) :
    (1-a*t)/(1-z*t) ≤ (1-slope t) + slope t * ((1-a)/(1-z)) := by
  have ha := sub_pos.mpr (mul_mem ⟨a_pos.le,a_lt_one⟩ ht).2
  have hd := sub_pos.mpr (mul_mem hz ht).2
  have he : (1-slope t) + slope t * ((1-a)/(1-z)) - (1-a*t)/(1-z*t) =
      t*(1-t)*(z-a)^2/((1-a*t)*(1-z)*(1-z*t)) := by
    unfold slope
    have ha' : 0 < 1-t*a := by rwa [mul_comm]
    have hd' : 0 < 1-t*z := by rwa [mul_comm]
    field_simp [ha'.ne',hd'.ne',ha.ne',hd.ne',(sub_pos.mpr hz.2).ne']
    ring
  exact sub_nonneg.mp (he.symm ▸ div_nonneg
    (mul_nonneg (mul_nonneg ht.1 (sub_nonneg.mpr ht.2)) (sq_nonneg _))
    (mul_nonneg (mul_nonneg ha.le (sub_nonneg.mpr hz.2.le)) hd.le))

theorem slope_range {t : ℝ} (ht : t ∈ Icc (0:ℝ) 1) : slope t ∈ Icc (0:ℝ) 1 := by
  have ha := sub_pos.mpr (mul_mem ⟨a_pos.le,a_lt_one⟩ ht).2
  exact ⟨div_nonneg (mul_nonneg ht.1 (sub_nonneg.mpr a_lt_one.le)) ha.le,
    (div_le_one ha).mpr (by linarith [ht.2])⟩

namespace Legal

variable {u w : ℝ} (l : Legal u w)
include l

theorem j_factor {v t : ℝ} (hv : v ∈ Ico (0:ℝ) 1) (ht : t ∈ Icc (0:ℝ) 1) :
    jGain u w v t = v * base₃ u w / (1 - c u w * v * t) := by
  have hw := sub_pos.mpr (mul_mem l.second
    (Ico_subset_Icc_self (mul_mem hv ht))).2
  rw [mul_comm v t] at hw
  have hc := sub_pos.mpr (mul_mem (mul_mem l.c_range (Ico_subset_Icc_self hv)) ht).2
  have he : 1 - a * inc u w (t*v) = (1-a*u)*(1-c u w*v*t)/(1-w*(t*v)) := by
    unfold inc c
    have hw' : 0 < 1-t*v*w := by rw [mul_comm (t*v) w]; exact hw
    field_simp [l.dena_pos.ne',hw.ne',hw'.ne']
    ring
  rw [jGain, g, he, base₃]
  have hw' : 0 < 1-v*w*t := by rw [show v*w*t = w*(t*v) by ring]; exact hw
  have hc' : 0 < 1-v*t*c u w := by rw [show v*t*c u w = c u w*v*t by ring]; exact hc
  field_simp [l.dena_pos.ne',hw.ne',hc.ne',hw'.ne',hc'.ne']

theorem j_nonneg {v t : ℝ} (hv : v ∈ Ico (0:ℝ) 1) (ht : t ∈ Icc (0:ℝ) 1) :
    0 ≤ jGain u w v t := by
  rw [l.j_factor hv ht]
  exact div_nonneg (mul_nonneg hv.1 l.base₃_pos.le)
    (sub_nonneg.mpr (mul_mem (mul_mem l.c_range (Ico_subset_Icc_self hv)) ht).2.le)

theorem j_chord {v t : ℝ} (hv : v ∈ Ico (0:ℝ) 1) (ht : t ∈ Icc (0:ℝ) 1) :
    (1-a*t) * jGain u w v t ≤ (1-slope t) * (v * C 0 u w) +
      slope t * ((1-a)*jGain u w v 1) := by
  rw [l.j_factor hv ht, l.j_factor hv (right_mem_Icc.mpr zero_le_one),mul_one,
    C,pow_zero,mul_one]
  have h := mul_le_mul_of_nonneg_right
    (chord _ _ (mul_mem l.c_range (Ico_subset_Icc_self hv)) ht)
    (mul_nonneg hv.1 l.base₃_pos.le)
  convert h using 1 <;> ring

theorem j_sum {v : ℝ} (hv : v ∈ Ico (0:ℝ) 1) :
    HasSum (fun j => (1-a)*(v^(j+1)*C j u w)) ((1-a)*jGain u w v 1) := by
  rw [l.j_factor hv (right_mem_Icc.mpr zero_le_one),mul_one,div_eq_mul_inv]
  have h := mul_mem l.c_range (Ico_subset_Icc_self hv)
  apply (((hasSum_geometric_of_lt_one h.1 h.2).mul_left (v*base₃ u w)).mul_left (1-a)).congr_fun
  intro j
  rw [C, mul_pow, pow_succ]
  ring

end Legal

namespace Data

variable (P : Data)

abbrev joint := P.ν.prod P.law

def pointJ (t : ℝ) (z : Joint) := jGain (U z.2) (W z.2) z.1 t

@[fun_prop] theorem pointJ_meas (t : ℝ) : Measurable (pointJ t) := by
  unfold pointJ jGain g inc free
  fun_prop

end Data
end ThreeSat.Stability
