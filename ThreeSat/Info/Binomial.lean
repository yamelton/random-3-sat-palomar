module
public import ThreeSat.Info.Observation
import all ThreeSat.Info.Observation
public import ThreeSat.Upper.Transforms
import all ThreeSat.Upper.Transforms
@[expose] public section


/-! A purely real transform for the two mixed moment indices. -/

open MeasureTheory Set Real Finset ThreeSat.Stability ThreeSat.Tree ThreeSat.Upper
noncomputable section

namespace ThreeSat.Info

abbrev Array2 := ℕ → ℕ → ℝ
def flip (z : Array2) (n l : ℕ) := row n (fun i => row l (z i))
def powerGap (n l : ℕ) (p : Point) := (1-X p)^n * (1-x p)^l

@[fun_prop] theorem powerGap_meas (n l : ℕ) : Measurable (powerGap n l) := by
  unfold powerGap
  fun_prop

theorem powerGap_nonneg (n l : ℕ) (p : Point) : 0 ≤ powerGap n l p :=
  mul_nonneg (pow_nonneg (sub_nonneg.mpr (Xr p).2) _) (pow_nonneg (xp p).le _)

theorem flip_pow (n l : ℕ) (a b : ℝ) :
    flip (fun i j => a^i*b^j) n l = (1-a)^n * (1-b)^l := by
  simp_rw [flip,row_mul,row_mul',row_pow]

theorem flip_flip_pow (n l : ℕ) (a b : ℝ) :
    flip (fun i j => (1-a)^i*(1-b)^j) n l = a^n * b^l := by
  rw [flip_pow,sub_sub_cancel,sub_sub_cancel]

variable {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω}

theorem mean_row {f : ℕ → Ω → ℝ} {a : ℕ → ℝ} (h : ∀ i, Mean μ (f i) (a i)) (n : ℕ) :
    Mean μ (fun p => row n (fun i => f i p)) (row n a) :=
  Mean.finite_sum (range (n+1)) (fun i _ => (h i).scale (signedChoose n i))

theorem mean_flip {f : ℕ → ℕ → Ω → ℝ} {a : Array2} (h : ∀ i j, Mean μ (f i j) (a i j))
    (n l : ℕ) : Mean μ (fun p => flip (fun i j => f i j p) n l) (flip a n l) :=
  mean_row (fun i => mean_row (h i) l) n

theorem Experiment.flip_mean (E : Experiment) (n l : ℕ) :
    Mean E.law (powerGap n l) (flip E.c n l) :=
  (mean_flip E.c_mean n l).congr (fun p => flip_pow n l (X p) (x p))

end ThreeSat.Info
