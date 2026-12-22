module
public import ThreeSat.Spectrum.Combine
import all ThreeSat.Spectrum.Combine
@[expose] public section


/-! The two centered identities, including cancellation for a pair of
insertions on the same side of the kernel. -/
open MeasureTheory Set Real Finset Filter ThreeSat.Stability ThreeSat.Info
open scoped ComplexConjugate NNReal Classical Topology
noncomputable section

namespace ThreeSat.Spectrum

open ThreeSat.Mellin


theorem mixed_baseline (a b : ℝ) :
    baseline a b - b*baseline a 1 - a*baseline 1 b + a*b*baseline 1 1 =
      kernel (1-a) (1-b) := by
  have he : 1 - (1-a)*(1-b) = a+b-a*b := by ring
  simp only [baseline,Mellin.kernel,ent,he,sub_sub_cancel,mul_one,one_mul,
    add_sub_cancel_left,add_sub_cancel_right]
  unfold Λ
  simp only [Real.log_one]
  ring

theorem same_baseline {a b : ℝ} (ha : 0 < a) (hb : 0 < b) :
    baseline (a*b) 1 - b*baseline a 1 - a*baseline b 1 + a*b*baseline 1 1 = 0 := by
  simp only [baseline,mul_one,one_mul,add_sub_cancel_left]
  unfold Λ
  rw [Real.log_mul ha.ne' hb.ne', Real.log_one]
  ring

theorem bare_mixed (a b : ℝ) (n : ℕ) (t : ℝ) :
    bare a b n t - b*bare a 1 n t - a*bare 1 b n t + a*b*bare 1 1 n t =
      (atom (root n t) a*conj (atom (root n t) b)).re := by
  simp only [bare,mode,wave_one,atom,root, map_sub,Complex.conj_ofReal,Complex.mul_re,
    Complex.conj_re,Complex.conj_im,Complex.sub_re,Complex.sub_im,
    Complex.ofReal_re, Complex.ofReal_im,Complex.one_re,Complex.one_im]
  split <;> ring

theorem bare_same {a b : ℝ} (ha : 0 < a) (hb : 0 < b) (n : ℕ) (t : ℝ) :
    bare (a*b) 1 n t - b*bare a 1 n t - a*bare b 1 n t + a*b*bare 1 1 n t =
      (atom (root n t) a*atom (root n t) b).re := by
  simp only [bare,mode,wave_prod ha hb,wave_one,map_one,atom,root,Complex.mul_re,
    Complex.mul_im,Complex.sub_re,Complex.sub_im,Complex.ofReal_re,Complex.ofReal_im,
    Complex.one_re,Complex.one_im]
  split <;> ring

variable (D : Densities)
theorem mixed_modes {a b : ℝ} (ha : a ∈ Ioc (0:ℝ) 1) (hb : b ∈ Ioc (0:ℝ) 1) :
    Modes (fun n t => numerator D n t*(atom (root n t) a*conj (atom (root n t) b)).re)
      (kernel (1-a) (1-b)) := by
  have h : (1:ℝ) ∈ Ioc (0:ℝ) 1 := ⟨zero_lt_one,le_rfl⟩
  refine ((((bare_modes D ha hb).sub ((bare_modes D ha h).scale b)).sub
    ((bare_modes D h hb).scale a)).add ((bare_modes D h h).scale (a*b))).congr
    (fun n t => ?_) (mixed_baseline a b)
  rw [← bare_mixed]
  ring

theorem same_modes {a b : ℝ} (ha : a ∈ Ioc (0:ℝ) 1) (hb : b ∈ Ioc (0:ℝ) 1) :
    Modes (fun n t => numerator D n t*(atom (root n t) a*atom (root n t) b).re) 0 := by
  have h : (1:ℝ) ∈ Ioc (0:ℝ) 1 := ⟨zero_lt_one,le_rfl⟩
  have hc : a*b ∈ Ioc (0:ℝ) 1 := ⟨mul_pos ha.1 hb.1,mul_le_one₀ ha.2 hb.1.le hb.2⟩
  refine ((((bare_modes D hc h).sub ((bare_modes D ha h).scale b)).sub
    ((bare_modes D hb h).scale a)).add ((bare_modes D h h).scale (a*b))).congr
    (fun n t => ?_) (same_baseline ha.1 hb.1)
  rw [← bare_same ha.1 hb.1]
  ring

end ThreeSat.Spectrum
