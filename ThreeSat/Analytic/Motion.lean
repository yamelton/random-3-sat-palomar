module
public import ThreeSat.Mesh.Test
import all ThreeSat.Mesh.Test
public import ThreeSat.Coordinate.Height
import all ThreeSat.Coordinate.Height
@[expose] public section


/-! Continuation in either frequency, with either orientation. -/
open MeasureTheory Set Real Finset Filter ThreeSat.Stability ThreeSat.Info
open scoped ComplexConjugate NNReal Classical Topology
noncomputable section

namespace ThreeSat.Analytic

open ThreeSat.Tree ThreeSat.Thin ThreeSat.Extremum ThreeSat.Mellin

open ThreeSat.Polarized

open ThreeSat.Mesh ThreeSat.Coordinate
open Complex (I)

structure Motion where
  a : ℂ
  b : ℂ
  c : ℝ
  e : ℝ
  ha : 1/2 ≤ a.re
  hb : -1/2 ≤ b.re
  hc : |c| ≤ 1
  he : |e| ≤ 1

namespace Motion
variable (m : Motion)

def mirror : Motion := ⟨conj m.a,conj m.b,-m.c,-m.e,m.ha,m.hb,
  by rw [abs_neg]; exact m.hc,by rw [abs_neg]; exact m.he⟩

def A (z : ℂ) := m.a + m.c*z*I
def B (z : ℂ) := m.b + m.e*z*I
def f (z : ℂ) (p : Point) := wave (m.A z) (post p) * wave (m.B z) (pre p)
def g (z : ℂ) (p : Point) :=
  m.f z p * ((log (post p):ℂ)*m.c*I+(log (pre p):ℂ)*m.e*I)
def M (E : Experiment) (z : ℂ) := ∫ p, m.f z p ∂E.law

theorem A_re (z : ℂ) : (m.A z).re = m.a.re - m.c*z.im := by simp [A,sub_eq_add_neg]
theorem B_re (z : ℂ) : (m.B z).re = m.b.re - m.e*z.im := by simp [B,sub_eq_add_neg]
theorem A_mirror (x : ℝ) : m.mirror.A x = conj (m.A x) := by simp [A,mirror]
theorem B_mirror (x : ℝ) : m.mirror.B x = conj (m.B x) := by simp [B,mirror]

variable {z : ℂ} (hz : z ∈ strip (19/40))

theorem A_bound {d : ℝ} (hh : z ∈ strip d) : 1/2 - d ≤ (m.A z).re := by
  have he : |m.c*z.im| ≤ d := by
    rw [abs_mul]
    exact (mul_le_of_le_one_left (abs_nonneg _) m.hc).trans hh
  rw [A_re]
  exact sub_le_sub m.ha ((le_abs_self _).trans he)

theorem B_bound {d : ℝ} (hh : z ∈ strip d) : -1/2 - d ≤ (m.B z).re := by
  have he : |m.e*z.im| ≤ d := by
    rw [abs_mul]
    exact (mul_le_of_le_one_left (abs_nonneg _) m.he).trans hh
  rw [B_re]
  exact sub_le_sub m.hb ((le_abs_self _).trans he)

theorem wave_star (x : ℝ) {v : ℝ} (hv : 0 ≤ v) :
    wave (m.mirror.A x) v = conj (wave (m.A x) v) := by
  rw [A_mirror]
  rcases hv.eq_or_lt with h|h
  · have hh : 0 < (m.A x).re := by simp [A_re]; linarith [m.ha]
    have hn : m.A x ≠ 0 := by intro he; simp [he] at hh
    simp [← h,wave,hn]
  rw [wave_exp h,wave_exp h,← Complex.exp_conj,map_mul,Complex.conj_ofReal]

theorem M_mirror (E : Experiment) (x : ℝ) : m.mirror.M E x = conj (m.M E x) := by
  rw [M,M,← integral_conj]
  apply integral_congr_ae
  filter_upwards with p
  rw [f,f,m.wave_star x (post_ok _).1,B_mirror,wave_exp (pre_ok _).1,
    wave_exp (pre_ok _).1,map_mul,← Complex.exp_conj,map_mul,Complex.conj_ofReal]

include hz

theorem A_pos : 0 < (m.A z).re := by linarith [m.A_bound hz]
theorem f_zero {p : Point} (hp : post p = 0) : m.f z p = 0 := by
  have hn : m.A z ≠ 0 := by
    intro he; have ht := m.A_pos hz; simp [he] at ht
  simp [f,hp,wave,Complex.zero_cpow hn]

theorem front_est (p : Point) : ‖wave (m.A z) (post p)‖ ≤ post p ^ ((1:ℝ)/40) := by
  rw [wave,Complex.norm_cpow_eq_rpow_re_of_nonneg (post_ok p).1 (m.A_pos hz).ne']
  exact Real.rpow_le_rpow_of_exponent_ge' (post_ok p).1 (post_ok p).2
    (by norm_num) (by linarith [m.A_bound hz])

theorem rear_est (p : Point) :
    ‖wave (m.B z) (pre p)‖ ≤ pre p ^ ((1:ℝ)/40) * xGap p := by
  rw [wave,Complex.norm_cpow_eq_rpow_re_of_pos (pre_ok p).1]
  change _ ≤ _ * (pre p)⁻¹
  rw [← Real.rpow_neg_one,← Real.rpow_add (pre_ok p).1]
  exact Real.rpow_le_rpow_of_exponent_ge (pre_ok p).1 (pre_ok p).2
    (by linarith [m.B_bound hz])

theorem front_le (p : Point) : ‖wave (m.A z) (post p)‖ ≤ 1 :=
  (m.front_est hz p).trans (rpow_le_one (post_ok p).1 (post_ok p).2 (by norm_num))

theorem rear_le (p : Point) : ‖wave (m.B z) (pre p)‖ ≤ xGap p :=
  (m.rear_est hz p).trans (mul_le_of_le_one_left (xg p).le
    (rpow_le_one (pre_ok p).1.le (pre_ok p).2 (by norm_num)))

theorem f_le (p : Point) : ‖m.f z p‖ ≤ xGap p := by
  rw [f,norm_mul]
  exact (mul_le_of_le_one_left (norm_nonneg _) (m.front_le hz _)).trans (m.rear_le hz _)

theorem f_int (E : Experiment) : Integrable (m.f z) E.law :=
  E.finite.mono' (Measurable.aestronglyMeasurable (by unfold f wave; fun_prop))
    (ae_of_all _ (m.f_le hz))

theorem M_le (E : Experiment) : ‖m.M E z‖ ≤ Coordinate.inv E :=
  (norm_integral_le_integral_norm _).trans
    (integral_mono (m.f_int hz E).norm E.finite (m.f_le hz))

end Motion
end ThreeSat.Analytic
