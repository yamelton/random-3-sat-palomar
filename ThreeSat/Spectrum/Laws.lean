module
public import ThreeSat.Spectrum.Band
import all ThreeSat.Spectrum.Band
public import ThreeSat.Spectrum.Center
import all ThreeSat.Spectrum.Center
@[expose] public section


open MeasureTheory Set Real Finset Filter ThreeSat.Stability ThreeSat.Info
open scoped ComplexConjugate NNReal Classical Topology
noncomputable section

namespace ThreeSat.Spectrum

open ThreeSat.Mellin


variable (D : Densities)

def topBand : Band Front where
  loc := root
  weight := numerator D
  loc_m := root_m
  weight_m n := by
    match n with
    | 0 => exact (D.meas _).div (by fun_prop)
    | 1 => exact (D.meas _).div_const _
    | n+2 => exact (D.meas _).div_const _
  pos n t := by
    match n with
    | 0 => exact div_nonneg (D.pos 1 t) (by positivity)
    | 1 => exact div_nonneg (D.pos 0 t) (by positivity)
    | n+2 => exact div_nonneg (D.pos (n+1) t) (by positivity)
  even n t := by
    match n with
    | 0 => simp [numerator,D.even]
    | 1 => simp [numerator,D.even]
    | n+2 => simp [numerator,D.even]

def bottomBand : Band Rear where
  loc := tail
  weight := denominator D
  loc_m := tail_m
  weight_m n := ((D.meas _).mul_const _).div_const _
  pos n t := div_nonneg (mul_nonneg (D.pos _ _) (by positivity)) (by norm_num)
  even n t := by simp [denominator,D.even]

variable {S : Type} [MeasurableSpace S] {μ : Measure S}

theorem sq_int {B : Band S} {f : S → ℂ} (hm : Measurable f) {x : ℝ}
    (hs : Modes (fun n t => B.weight n t * (f (B.loc n t)*conj (f (B.loc n t))).re) x) :
    Integrable (fun s => ‖f s‖^2) B.law := by
  simp_rw [Complex.mul_conj,Complex.ofReal_re,Complex.normSq_eq_norm_sq] at hs
  exact B.nonneg (by fun_prop) (fun _ => sq_nonneg _) hs

theorem mul_int {f g : S → ℂ} (hf : Measurable f) (hg : Measurable g)
    (hi : Integrable (fun s => ‖f s‖^2) μ) (hj : Integrable (fun s => ‖g s‖^2) μ) :
    Integrable (fun s => f s * g s) μ ∧ Integrable (fun s => f s * conj (g s)) μ := by
  have he (s : S) : ‖f s‖ * ‖g s‖ ≤ ‖f s‖^2+‖g s‖^2 := by
    nlinarith only [sq_nonneg (‖f s‖-‖g s‖),sq_nonneg (‖f s‖),sq_nonneg (‖g s‖)]
  exact ⟨(hi.add hj).mono' (hf.mul hg).aestronglyMeasurable
      (ae_of_all _ fun s => (norm_mul _ _).le.trans (he s)),
    (hi.add hj).mono' (hf.mul (Complex.continuous_conj.measurable.comp hg)).aestronglyMeasurable
      (ae_of_all _ fun s => by rw [norm_mul,Complex.norm_conj]; exact he s)⟩

@[fun_prop] theorem atom_meas (a : ℝ) : Measurable (fun s => atom s a) := by
  unfold atom wave; fun_prop

@[fun_prop] theorem wave_meas (a : ℝ) : Measurable (fun t : Rear => wave t.val a) := by
  unfold wave; fun_prop

theorem top_sq {a : ℝ} (ha : a ∈ Ioc (0:ℝ) 1) :
    Integrable (fun s => ‖atom s a‖^2) (topBand D).law :=
  sq_int (B:=topBand D) (atom_meas a) (mixed_modes D ha ha)

theorem bottom_sq {a : ℝ} (ha : a ∈ Ioc (0:ℝ) 1) :
    Integrable (fun t : Rear => ‖wave t.val a‖^2) (bottomBand D).law :=
  sq_int (B:=bottomBand D) (wave_meas a) (side_modes D ha ha)

theorem atom_neg {a : ℝ} (ha : 0 < a) (n : ℕ) (t : ℝ) :
    atom (root n (-t)) a = conj (atom (root n t) a) := by
  simp only [atom,root,wave_neg ha,map_sub,Complex.conj_ofReal]

end ThreeSat.Spectrum

