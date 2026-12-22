module
public import SatTint
import all SatTint
public import ThreeSat.Phase.Anchor
import all ThreeSat.Phase.Anchor
public import ThreeSat.Radar.Beam
import all ThreeSat.Radar.Beam
@[expose] public section

open Set Filter Finset Real Metric
open scoped Classical Topology
noncomputable section

namespace ThreeSat.Tint

open ThreeSat.Stencil ThreeSat.Enclosure ThreeSat.Packet ThreeSat.Linear
open scoped ComplexConjugate
set_option exponentiation.threshold 1024

open MeasureTheory ThreeSat.Info ThreeSat.Tree ThreeSat.Mellin ThreeSat.Thin ThreeSat.Coordinate
open scoped NNReal

open ThreeSat.Radar ThreeSat.Analytic ThreeSat.Spectrum ThreeSat.Weights

open ThreeSat.Stability ThreeSat.Hardy ThreeSat.Reference ThreeSat.Quadrature ThreeSat.Mesh


variable {a : Chart} {μ : Measure Msg} {j k : ℕ}

theorem entry_ok (ha : paid a (marks atoms) = true) (h : Realizes μ atoms)
    (hj : j < J) (hk : k < K) :
    Holds (entry a j k) (Phase.readout μ (Phase.arg D0 j k)) := by
  have hw := Phase.panel_ok h (show 0<D0 by decide) hj hk
  simp only [paid,rangeAll,List.all_eq_true,List.mem_range,decide_eq_true_eq] at ha
  obtain ⟨hl,hu⟩ := ha j hj k hk
  exact Holds.iff.mpr ⟨le_trans (Int.cast_le.mpr hl) hw.low,hw.high.trans (Int.cast_le.mpr hu)⟩

theorem levels_ok [IsProbabilityMeasure μ] {r : ℝ≥0} (ha : paid a (marks atoms) = true)
    (h : Phase.Input μ r) (hj : j < J) (hk : k < K) :
    Holds (Phase.cell (levels a) j k) (Phase.value μ r (Phase.arg D0 j k)) := by
  obtain ⟨ν,hν,hv,hb,hc,hd⟩ := h.approx
  simp only [levels,Phase.cell,show @Phase.lookup = @Radar.get from rfl,arr_lookup _ hj,arr_lookup _ hk]
  apply h.rate.mul
  refine Holds.sub (Holds.grow (entry_ok ha hv hj hk) ?_) Enclosure.one
  have hw := Phase.near hb hc hd (by norm_num) (w:=Phase.arg D0 j k)
    (by change 0 ≤ (j:ℝ)/2; positivity)
  exact (mul_le_mul_of_nonneg_right hw dpos.le).trans (Phase.toll_bound _ (by decide)
    (hk.le.trans (show K ≤ 1000*D0 by decide)))

end ThreeSat.Tint
