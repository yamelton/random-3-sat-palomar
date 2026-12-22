module
public import ThreeSat.Polarized.Energy
import all ThreeSat.Polarized.Energy
@[expose] public section


/-! The second background replaces both fields by their geometric
mean. A common positive column test controls the sum. -/
open MeasureTheory Set Real Finset Filter ThreeSat.Stability ThreeSat.Info
open scoped ComplexConjugate NNReal Classical Topology
noncomputable section

namespace ThreeSat.Polarized

open ThreeSat.Tree ThreeSat.Thin ThreeSat.Extremum ThreeSat.Mellin


def center (p : Pair) : Factor :=
  ⟨√(p.1.val*p.2.val),Real.sqrt_pos.mpr (mul_pos p.1.2.1 p.2.2.1),
    Real.sqrt_le_one.mpr (mul_le_one₀ p.1.2.2 p.2.2.1.le p.2.2.2)⟩
def balance (p : Pair) : Pair := (center p,center p)
def mix (p : Pair) (f : Pair → ℝ) := (2*f p+11/10*f (balance p))/3
def test (j : ℕ) (p : Pair) := mix p (fun v => target (U v) (W v) j)
def SchurCheck (P : Process) : Prop :=
  ∀ j, β * moment P.data.ν (j+1) * (∫ p, test j p ∂P.data.law) ≤ hvec j

@[fun_prop] theorem center_m : Measurable center := by
  apply Measurable.subtype_mk
  fun_prop

@[fun_prop] theorem bal_m : Measurable balance := center_m.prodMk center_m

theorem bal_swap (p : Pair) : balance p.swap = balance p := by
  have he : center p.swap = center p := Subtype.ext (congrArg Real.sqrt (mul_comm _ _))
  simp [balance,he]

theorem test_mem (j : ℕ) (p : Pair) : test j p ∈ Icc (0:ℝ) 104 := by
  have h := targ_range (legal p) j
  have k := targ_range (legal (balance p)) j
  unfold test mix
  constructor <;> linarith only [h.1,h.2,k.1,k.2]

theorem test_anti (p : Pair) : Antitone (fun j => test j p) := by
  intro i j hij
  unfold test mix
  have h := targ_anti (legal p) hij
  have k := targ_anti (legal (balance p)) hij
  linarith

variable (P : Process) (E : Experiment)

theorem test_mean (j : ℕ) :
    Mean P.data.law (test j) (∫ p, test j p ∂P.data.law) := by
  refine Mean.of_int ((integrable_const (104:ℝ)).mono' ?_ (ae_of_all _ fun p => ?_))
  · exact (show Measurable (test j) by unfold test mix target row ratio free; fun_prop).aestronglyMeasurable
  · rw [Real.norm_eq_abs,abs_of_nonneg (test_mem j p).1]; exact (test_mem j p).2

def partialValue (E : Experiment) (n : ℕ) (p : Pair) :=
  mix p (fun v => short n (U v) (W v) E)
def fullValue (E : Experiment) (p : Pair) :=
  mix p (fun v => full (U v) (W v) E)

theorem partial_m (n : ℕ) : Measurable (partialValue E n) := by
  have hm := (short_m E n).comp (U_measurable.prodMk W_measurable)
  exact ((hm.const_mul _).add ((hm.comp bal_m).const_mul _)).div_const _

theorem partial_limit (p : Pair) :
    Tendsto (fun n => partialValue E n p) atTop (𝓝 (fullValue E p)) :=
  (((short_lim (legal p) E).const_mul _).add
    ((short_lim (legal (balance p)) E).const_mul _)).div_const _

theorem partial_le (n : ℕ) (p : Pair) :
    ‖partialValue E n p‖ ≤ 2*(∫ z, xGap z ∂E.law) := by
  have h := abs_le.mp (short_bound (legal p) E n)
  have k := abs_le.mp (short_bound (legal (balance p)) E n)
  rw [partialValue,mix,Real.norm_eq_abs]
  exact abs_le.mpr (by constructor <;> linarith only [h.1,h.2,k.1,k.2])

theorem partial_int (n : ℕ) : Integrable (partialValue E n) P.data.law :=
  (integrable_const _).mono' (partial_m E _).aestronglyMeasurable (ae_of_all _ (partial_le E n))

theorem main_limit :
    Tendsto (fun n => ∫ p, partialValue E n p ∂P.data.law)
      atTop (𝓝 (∫ p, fullValue E p ∂P.data.law)) :=
  tendsto_integral_of_dominated_convergence _
    (fun n => (partial_m E n).aestronglyMeasurable) (integrable_const _)
      (fun n => ae_of_all _ (partial_le E n)) (ae_of_all _ (partial_limit E))

end ThreeSat.Polarized

