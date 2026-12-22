module
public import ThreeSat.Analytic.Test
import all ThreeSat.Analytic.Test
public import ThreeSat.Mesh.Tensor
import all ThreeSat.Mesh.Tensor
@[expose] public section


/-! The finite product rule applied to the nonlinear reward.
The majorant, precision and retained samples are parameters. -/
open MeasureTheory Set Real Finset Filter ThreeSat.Stability ThreeSat.Info
open scoped ComplexConjugate NNReal Classical Topology
noncomputable section

namespace ThreeSat.Analytic

open ThreeSat.Tree ThreeSat.Thin ThreeSat.Extremum ThreeSat.Mellin

open ThreeSat.Polarized

open ThreeSat.Mesh ThreeSat.Coordinate
open Complex (I)

open ThreeSat.Spectrum

theorem outer_sum : ∃ U ≤ 4, HasSum outer U := by
  have hh := (mass_series.mul_left 4)
  have he := (Summable.of_nonneg_of_le (fun n => (outer_pos n).le)
    outer_bound hh.summable).hasSum
  exact ⟨_,(hasSum_le outer_bound he hh).trans_eq (mul_one _),he⟩

theorem lift_meas (E D : Experiment) (r : ℝ≥0) : Measurable (liftAt E D r) := by
  unfold liftAt Mellin.gap
  have he := level_m E r
  have hd := level_m D r
  exact ((he.exp.sub hd.exp).sub ((he.sub hd).mul hd.exp))

namespace Match
variable {A : Densities} {E D : Experiment} {r : ℝ≥0} {N : ℝ}
  (h : Match E D r) (ha : Canonical A) (hn : 0 < N)
include h ha

theorem rows_int (s : Front) :
    Integrable (fun y => liftAt E D r (s,y)) (bottomBand A).law := by
  have hi (k : ℕ) := (ha.bottom_rule width_pos le_rfl (show 0<(1:ℝ) from zero_lt_one)
    k (h.bottom s k)).ints
  letI : IsProbabilityMeasure (bottomBand A).law := rear_prob (frame A)
  refine (integrable_const (μ:=(bottomBand A).law) (33000:ℝ)).mono'
    ((lift_meas _ _ _).comp (measurable_const.prodMk measurable_id)).aestronglyMeasurable ?_
  have hb (s : Front) (t : Rear) : ‖liftAt E D r (s,t)‖ ≤ 33000 := by
    let m : Motion := ⟨s,t,0,0,s.2,t.2,by norm_num,by norm_num⟩
    have he := m.cost_bound h.left h.right (z:=(↑(0:ℝ))) (by simpa [strip] using width_pos.le)
    have hw (G : Experiment) : m.M G 0 = out G s t := by
      simp only [Motion.M,Motion.f,Motion.A,Motion.B,m,mul_zero,zero_mul,add_zero,out,character]
    rw [Motion.cost,m.val_eq E r 0,m.val_eq D r 0,Complex.ofReal_zero,hw,hw] at he
    rw [← Complex.norm_real]
    simpa only [liftAt,level,Mellin.gap,residue,Complex.ofReal_mul,Complex.ofReal_sub,
      Complex.ofReal_exp] using he
  exact ae_of_all _ (hb s)

include hn
theorem rows (s : Front) :
    Tested N (fun j x => denominator A j x * liftAt E D r (s,Spectrum.tail j x))
      (∫ y, liftAt E D r (s,y) ∂(bottomBand A).law) (33000*toll width N) := by
  apply Tested.band (B:=bottomBand A) (g:=fun t => liftAt E D r (s,t))
    ((lift_meas E D r).comp (measurable_const.prodMk measurable_id)) (h.rows_int ha s)
    (fun j => ha.bottom_rule width_pos le_rfl hn j (h.bottom s j))
    ((mass_series.mul_right 33000).mul_left (toll width N))
  exact le_of_eq (by ring)

theorem columns :
    ∀ᵐ y ∂(bottomBand A).law,
      Tested N (fun j x => numerator A j x * liftAt E D r (Spectrum.root j x,y))
        (∫ z, liftAt E D r (z,y) ∂(topBand A).law) (800000*toll width N) := by
  obtain ⟨b,hb,hs⟩ := outer_sum
  filter_upwards [(h.site_int (frame A)).prod_left_ae] with y hy
  apply Tested.band (B:=topBand A) (g:=fun z => liftAt E D r (z,y))
    ((lift_meas E D r).comp (measurable_id.prodMk measurable_const)) hy
    (fun j => ha.top_rule width_pos le_rfl hn (h.top j y))
    ((hs.mul_right 200000).mul_left (toll width N))
  linarith only [mul_le_mul_of_nonneg_left hb (toll_nn width_pos hn)]

theorem quadrature {Y : Rear → ℝ} {a b : ℝ} {w v : ℕ → ℝ}
    (hc : Cover A N (liftAt E D r) Y w v a b) (S T : Finset Pick) :
    (∫ z, liftAt E D r z ∂(frame A).law) ≤ kept A N (liftAt E D r) S T +
      loss A N width a b (800000*toll width N) (33000*toll width N) w v S T :=
  tensor_upper ha width_pos le_rfl hn hc (h.site_int (frame A)) (h.columns ha hn)
    (fun _ => h.rows ha hn _) (fun _ => h.rows_int ha _) S T

end Match
end ThreeSat.Analytic
