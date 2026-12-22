module
public import Unified.ConcreteSiteKernel
import all Unified.ConcreteSiteKernel
public import Unified.ConcreteSiteBackground
import all Unified.ConcreteSiteBackground
@[expose] public section


/-! All fields of the fixed-count construction, including the two-insertion
kernel. The resulting variational site has no auxiliary law hypotheses. -/
noncomputable section
namespace Unified.ConcreteSite
open MeasureTheory Filter Set Stationarity Stationarity.Signs Stationarity.PoissonMix
open Unified.Quotient
open scoped unitInterval ENNReal

open Topology

def rowsAt {w v : Intensity} {q : ℝ} (hw : Fits w q) (hv : Fits v q) :
    RowData w v (background w) (background v) where
  q := q
  pos := hw.pos
  B i j := ((mark hw).table (mark hv) i j).bg
  empty := by rw [Batch.table_left,Batch.copies,Batch.start_mean]
  old i j := by rw [Batch.table_old, Batch.padded]
  fresh i j := by rw [Batch.table_fresh, Batch.padded]
  kernel := (mark hw).kernel (mark hv)
  left := by simp_rw [Batch.table_left]; exact mean_series w hw
  right := by simp_rw [Batch.table_right]; exact mean_series v hv
  output n := by simp_rw [Batch.table_left]; exact output_series w hw n

def rows (w v : Intensity) : RowData w v (background w) (background v) :=
  rowsAt (common_fits w v).1 (common_fits w v).2

def site := siteOfRows background rows

theorem site_mean (w : Intensity) : site.S w = (background w).mean := rfl
theorem site_output (w : Intensity) : site.a w = (background w).output := rfl

theorem tangent (w v : Intensity) :
    (background w).mean + 2 * (∑' j, Dterm (moments w.val) (moments v.val)
      (moments (background w).output.val) j) ≤ (background v).mean :=
  site.tangent w v

variable {d : ℕ} {r : ℝ}

theorem exact_sup (hd : 0 < d) (hr : 0 < r) :
    (⨆ w : Intensity, (G d r (background w).mean (moments w.val) : EReal)) =
      ⨆ y : Literal, (site.trial hd r y : EReal) :=
  site.exact_sup hd hr

theorem firstzero (hd : 0 < d) (hr : 0 < r) :
    (∃ w : Intensity, w.val ≠ 0 ∧ site.quotient d w ≤ r) ↔
    (∃ y : Literal, moments y.val ≠ 0 ∧ 0 ≤ site.trial hd r y) :=
  site.firstzero hd hr positive

theorem quotient_pos (hd : 0 < d) (w : Intensity) (hw : w.val ≠ 0) :
    0 < site.quotient d w := by
  have H := moments_regular w.property.2.2.1 w.property.2.2.2
  have h₀ : 0 < moments w.val 0 :=
    lt_of_le_of_ne (H.nn 0) (Ne.symm (mt (intensity_zero w).mp hw))
  have hb : 0 < B d (moments w.val) := by
    refine lt_of_lt_of_le (b := Bterm d (moments w.val) 0)
      (div_pos (Real.rpow_pos_of_pos h₀ _) (den_pos _)) ?_
    exact (H.B_sm hd).le_tsum 0 fun n _ =>
      div_nonneg (Real.rpow_nonneg (H.nn n) _) (den_pos n).le
  exact pow_pos (div_pos (mul_pos (scale_pos hd) hb) ((positive w).mpr hw)) _

theorem minimizing (hd : 0 < d) (w : Intensity) (hw : w.val ≠ 0)
    (he : r = site.quotient d w)
    (hmin : ∀ v : Intensity, v.val ≠ 0 → site.quotient d w ≤ site.quotient d v) :
    w = omega hd r (site.a w) ∧ site.a (omega hd r (site.a w)) = site.a w ∧
    site.trial hd r (site.a w) = 0 :=
  site.minimizing hd (he.symm ▸ quotient_pos hd w hw) w ((positive w).mpr hw) he
    (fun v hv => hmin v ((positive v).mp hv))

theorem local_minimizing (hd : 0 < d) (w : Intensity) (hw : w.val ≠ 0)
    (he : r = site.quotient d w)
    (hmin : ∀ᶠ t in 𝓝[>] (0:ℝ), let v := segment w (omega hd r (site.a w)) t
      v.val ≠ 0 → site.quotient d w ≤ site.quotient d v) :
    w = omega hd r (site.a w) ∧ site.a (omega hd r (site.a w)) = site.a w ∧
    site.trial hd r (site.a w) = 0 := by
  apply site.local_minimizing hd (he.symm ▸ quotient_pos hd w hw) w ((positive w).mpr hw) he
  filter_upwards [hmin] with t ht
  exact fun hv => ht ((positive _).mp hv)

end Unified.ConcreteSite
