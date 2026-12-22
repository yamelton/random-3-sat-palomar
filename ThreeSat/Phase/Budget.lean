module
public import ThreeSat.Phase.Panel
import all ThreeSat.Phase.Panel
public import ThreeSat.Weights.Columns
import all ThreeSat.Weights.Columns
@[expose] public section


/-! Incorporating the distance between the trial and the true law. -/
open MeasureTheory Set Real Finset Filter ThreeSat.Stability ThreeSat.Info
open scoped ComplexConjugate NNReal Classical Topology
noncomputable section

namespace ThreeSat.Phase

open ThreeSat.Tree ThreeSat.Thin ThreeSat.Extremum ThreeSat.Mellin

open ThreeSat.Polarized

open ThreeSat.Coordinate ThreeSat.Analytic
open Complex (I)

open ThreeSat.Hardy ThreeSat.Reference ThreeSat.Quadrature Metric

open ThreeSat.Enclosure
set_option exponentiation.threshold 1024


variable {N j k : ℕ}

theorem toll_ok (hn : 0 < N) (hk : k ≤ 1000*N) :
    Holds (toll N k) (exp (π/2*|(arg N j k).im|)/10^11) := by
  have hh := ThreeSat.Weights.pi_ok.mul (rat (k:ℤ) (show 0<(4:ℤ)*N by positivity))
  rw [Int.cast_natCast,Int.cast_mul,Int.cast_ofNat,Int.cast_natCast] at hh
  have hu : π*((k:ℝ)/(4*N)) ≤ 2^13 := by
    rw [← mul_div_assoc,div_le_iff₀ (by positivity)]
    have hi : (k:ℝ) ≤ 1000*N := by exact_mod_cast hk
    linarith only [mul_le_mul_of_nonneg_right pi_lt_four.le (Nat.cast_nonneg (α:=ℝ) k),
      hi,Nat.cast_nonneg (α:=ℝ) N]
  have hw := (hh.exp (by rw [abs_of_nonneg (by positivity)]; exact hu)).div
    (show (0:ℤ)<10^11 by positivity)
  rw [Int.cast_pow,Int.cast_ofNat] at hw
  change Holds _ (exp (π/2*|(k:ℝ)/(2*N)|)/10^11)
  rw [abs_of_nonneg (by positivity),show π/2*((k:ℝ)/(2*N))=π*(k/(4*N:ℝ)) by ring]
  exact hw

theorem toll_bound (j : ℕ) (hn : 0 < N) (hk : k ≤ 1000*N) :
    (3/10^11 * bound (arg N j k))*D ≤ budget N j k := by
  have hw := ((toll_ok (j:=j) hn hk).scale (3*2^((j+1)/2))).high
  simp only [Int.cast_mul,Int.cast_pow,Int.cast_ofNat] at hw
  refine le_trans (mul_le_mul_of_nonneg_right ?_ dpos.le) hw
  have he : (2:ℝ)^(arg N j k).re ≤ 2^((j+1)/2) := by
    rw [← Real.rpow_natCast]
    apply Real.rpow_le_rpow_of_exponent_le (by norm_num)
    change (j:ℝ)/2 ≤ _
    rw [div_le_iff₀ (by norm_num)]
    exact_mod_cast (show j ≤ ((j+1)/2)*2 by omega)
  rw [bound]
  linarith only [mul_le_mul_of_nonneg_right he (Real.exp_pos (π/2*|(arg N j k).im|)).le]

def value (μ : Measure Msg) (r : ℝ≥0) (w : ℂ) :=
  2*(r:ℝ)*(readout μ w-1)

structure Input (μ : Measure Msg) (r : ℝ≥0) : Prop where
  rate : Holds rateBox (2*(r:ℝ))
  approx : ∃ ν : Measure Msg, IsProbabilityMeasure ν ∧ Realizes ν atoms ∧
    Near μ ν (3/10^11) ∧ Hardy.Finite μ ∧ Hardy.Finite ν

theorem levels_ok {μ : Measure Msg} [IsProbabilityMeasure μ] {r : ℝ≥0} (h : Input μ r)
    {J K : ℕ} (hn : 0 < N) (hj : j < J) (hk : k < K) (hu : k ≤ 1000*N) :
    Holds (cell (levels N J K (marks atoms)) j k) (value μ r (arg N j k)) := by
  obtain ⟨ν,hν,ha,hb,hc,hd⟩ := h.approx
  simp only [levels,cell,get _ hj,get _ hk]
  apply h.rate.mul
  refine Holds.sub (Holds.grow (panel_ok ha hn hj hk) ?_) Enclosure.one
  have hw := near hb hc hd (by norm_num) (w:=arg N j k)
    (by change 0 ≤ (j:ℝ)/2; positivity)
  exact (mul_le_mul_of_nonneg_right hw dpos.le).trans (toll_bound _ hn hu)

end ThreeSat.Phase

