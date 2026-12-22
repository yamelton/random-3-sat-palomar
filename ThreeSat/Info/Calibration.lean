module
public import ThreeSat.Info.Sign
import all ThreeSat.Info.Sign
@[expose] public section


/-! The mean constraint survives a whole Poisson batch. -/

open MeasureTheory Set Real ThreeSat.Stability ThreeSat.Tree ThreeSat.Upper
open scoped NNReal
noncomputable section

namespace ThreeSat.Info.Experiment
variable {E : Experiment}

theorem orthogonal (h : E.Calibrated) (l : ℕ) :
    Mean E.law (fun p => (X p-x p)*x p^l) 0 := by
  refine ((E.c_mean 1 l).sub (E.b_mean (l+1))).congr ?_ ?_
  · intro p
    rw [mixed,pow_one,pow_succ',sub_mul]
  · rw [h,sub_self]

theorem orthogonal_row {f g : Point → ℝ}
    (h : ∀ l : ℕ, Mean E.law (fun p => f p*g p^l) 0) (k : ℕ) :
    Mean E.law (fun p => f p*(1-g p)^k) 0 := by
  refine (mean_row (f := fun l p => f p*g p^l) (a := fun _ => 0) h k).congr ?_ ?_
  · intro p
    rw [row_mul,row_pow]
  · simp [row]

theorem Calibrated.powerGap_eq (h : E.Calibrated) (l : ℕ) :
    flip E.c 1 l = flip E.c 0 (l+1) := by
  have he := orthogonal_row (f := fun p => X p-x p) (g := x) (orthogonal h) l
  have ha := ((E.flip_mean 0 (l+1)).sub (E.flip_mean 1 l))
  have hi : Mean E.law (fun p => (X p-x p)*(1-x p)^l) (flip E.c 0 (l+1) - flip E.c 1 l) := by
    refine ha.congr ?_
    intro p
    rw [powerGap,powerGap,pow_zero,pow_one,pow_succ _ l]
    ring
  exact (sub_eq_zero.mp (hi.eq.symm.trans he.eq)).symm

theorem Calibrated.sign (h : E.Calibrated) (r : ℝ≥0) : (E.sign r).Calibrated := by
  have he (l : ℕ) : Mean (E.sign r).law (fun p => (X p-x p)*(1-x p)^l) 0 := by
    refine ((E.sign_mixed r 0 (l+1)).sub (E.sign_mixed r 1 l)).congr ?_ ?_
    · intro p
      rw [powerGap,powerGap,pow_zero,pow_one,pow_succ _ l]
      ring
    · rw [poissonFlip,poissonFlip,h.powerGap_eq,sub_self]
  intro l
  have hr := orthogonal_row (f := fun p => X p-x p) (g := fun p => 1-x p) he l
  simp only [sub_sub_cancel] at hr
  have ht := ((E.sign r).c_mean 1 l).sub ((E.sign r).b_mean (l+1))
  have hu : Mean (E.sign r).law (fun p => (X p-x p)*x p^l)
      ((E.sign r).c 1 l - (E.sign r).b (l+1)) := by
    refine ht.congr ?_
    intro p
    rw [mixed,pow_one,pow_succ',sub_mul]
  exact sub_eq_zero.mp (hu.eq.symm.trans hr.eq)

end ThreeSat.Info.Experiment
