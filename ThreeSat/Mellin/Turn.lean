module
public import ThreeSat.Mellin.Calibrated
import all ThreeSat.Mellin.Calibrated
public import ThreeSat.Mellin.Pairing
import all ThreeSat.Mellin.Pairing
public import ThreeSat.Mellin.Site
import all ThreeSat.Mellin.Site
@[expose] public section


/-! Changing the tangent point. The holomorphic part of the linear
correction integrates to zero by the same-side kernel identity. -/
open MeasureTheory Set Real Finset Filter ThreeSat.Stability ThreeSat.Info
open scoped ComplexConjugate NNReal Classical Topology
noncomputable section

namespace ThreeSat.Mellin

open ThreeSat.Tree ThreeSat.Thin ThreeSat.Extremum ThreeSat.Blind


def liftAt (E D : Experiment) (r : ℝ≥0) (z : Node) :=
  gap (level E r z.1 z.2) (level D r z.1 z.2)

theorem scalar_turn (u v w : ℝ) :
    gap u v = gap u w - gap v w - (u-v)*(exp v-exp w) := by
  unfold gap; ring

theorem scalar_factor (A B d : ℂ) :
    d.re*(‖A‖^2-‖B‖^2) = (A*d*conj (A-B)).re + ((A-B)*d*conj B).re := by
  rw [← Complex.add_re,show A*d*conj (A-B)+(A-B)*d*conj B = d*(A*conj A-B*conj B)
    by rw [map_sub]; ring]
  simp only [Complex.mul_conj,Complex.mul_re,Complex.sub_re,Complex.sub_im,
    Complex.ofReal_re,Complex.ofReal_im,Complex.normSq_eq_norm_sq]
  ring

def change (E D G : Experiment) (z : Node) :=
  ((osc E z.1 z.2 - osc D z.1 z.2).re)*(‖out G z.1 z.2‖^2-‖out G unit z.2‖^2)

theorem change_mean (F : Frame) {E D : Experiment} (G : Experiment)
    (hu : ∀ t, out E unit t = out D unit t) :
    Mean F.law (change E D G) (bilinear (merge G E) G - bilinear (merge G D) G) := by
  have ha := (F.cross (merge G E) G).sub (F.cross (merge G D) G)
  have hb := (F.flat G E G).sub (F.flat G D G)
  refine (ha.add hb).congr (fun z => ?_) (by ring)
  rw [change,scalar_factor,← Complex.sub_re,← Complex.sub_re,← sub_mul,← sub_mul,
    ← mul_sub]
  have hw :
      osc (merge G E) z.1 z.2 - osc (merge G D) z.1 z.2 =
        out G z.1 z.2 * (osc E z.1 z.2 - osc D z.1 z.2) := by
    simp only [osc,out_merge,hu]
    ring
  rw [hw]
  rfl

theorem turn_mean (F : Frame) {E D : Experiment} (r : ℝ≥0)
    (hu : ∀ t, out E unit t = out D unit t) :
    Mean F.law (liftAt E D r) ((E.sign r).square - (D.sign r).square -
      2*(r:ℝ)*(bilinear (merge (D.sign r) E) (D.sign r) -
        bilinear (merge (D.sign r) D) (D.sign r))) := by
  have hh := (site_mean F E r).sub (site_mean F D r)
  refine (hh.sub ((change_mean F (D.sign r) hu).scale (2*(r:ℝ)))).congr (fun z => ?_)
  rw [liftAt,scalar_turn _ _ (level D r unit z.2),charge,charge,change,
    ← level_eq,← level_eq]
  simp only [level,osc,hu,Complex.sub_re]
  ring

end ThreeSat.Mellin
