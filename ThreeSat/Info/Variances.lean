module
public import ThreeSat.Info.Series
import all ThreeSat.Info.Series
@[expose] public section


/-! The two variances appearing in the quantitative information gap. -/

open MeasureTheory Set Real ThreeSat.Stability ThreeSat.Tree
noncomputable section

namespace ThreeSat.Info.Experiment
variable (E : Experiment)

def explained := E.c 2 0 - E.b 2
def hidden := E.b 1 - E.c 2 0
def Blind : Prop := E.explained = 0
def Hard : Prop := E.hidden = 0

theorem explained_mean (h : E.Calibrated) :
    Mean E.law (fun p => (X p-x p)^2) E.explained := by
  refine (((E.c_mean 2 0).sub ((E.c_mean 1 1).scale 2)).add (E.b_mean 2)).congr ?_ ?_
  · intro p
    unfold mixed
    ring
  · rw [h,explained]
    ring

theorem hidden_mean (h : E.Calibrated) :
    Mean E.law (fun p => X p*(1-X p)) E.hidden := by
  refine ((E.c_mean 1 0).sub (E.c_mean 2 0)).congr ?_ ?_
  · intro p
    unfold mixed
    ring
  · rw [h]; rfl

theorem explained_nonneg (h : E.Calibrated) : 0 ≤ E.explained :=
  (E.explained_mean h).nonneg (fun _ => sq_nonneg _)

theorem hidden_nonneg (h : E.Calibrated) : 0 ≤ E.hidden :=
  (E.hidden_mean h).nonneg (fun p => mul_nonneg (Xr p).1 (sub_nonneg.mpr (Xr p).2))

theorem total : E.explained + E.hidden = E.b 1 - E.b 2 := by
  unfold explained hidden
  ring

theorem blind_iff (h : E.Calibrated) :
    E.Blind ↔ ∀ᵐ p ∂E.law, X p = x p := by
  rw [Blind,← (E.explained_mean h).eq, integral_eq_zero_iff_of_nonneg
    (fun p => sq_nonneg _) (E.explained_mean h).integrable]
  change (∀ᵐ p ∂E.law, (X p-x p)^2 = 0) ↔ _
  simp only [sq_eq_zero_iff,sub_eq_zero]

theorem hard_iff (h : E.Calibrated) :
    E.Hard ↔ ∀ᵐ p ∂E.law, X p = 0 ∨ X p = 1 := by
  rw [Hard,← (E.hidden_mean h).eq,integral_eq_zero_iff_of_nonneg
    (fun p => mul_nonneg (Xr p).1 (sub_nonneg.mpr (Xr p).2)) (E.hidden_mean h).integrable]
  change (∀ᵐ p ∂E.law, X p*(1-X p) = 0) ↔ _
  simp only [mul_eq_zero,sub_eq_zero,eq_comm (a := (1:ℝ))]

theorem blind_gain (h : E.Calibrated) (he : E.Blind) : E.gain = 0 := by
  have ha := (E.blind_iff h).mp he
  rw [gain,← show (∫ _p, (0:ℝ) ∂E.law) = 0 by simp]
  apply integral_congr_ae
  filter_upwards [ha] with p hp
  rw [info,hp,mul_div_cancel_left₀ _ (xp p).ne',sub_self]

theorem hard_loss (h : E.Calibrated) (he : E.Hard) : E.loss = 0 := by
  have ha := (E.hard_iff h).mp he
  rw [loss,← show (∫ _p, (0:ℝ) ∂E.law) = 0 by simp]
  apply integral_congr_ae
  filter_upwards [ha] with p hp
  rcases hp with hp|hp <;> simp [uncertainty,ent,hp]

theorem blind_flip (h : E.Calibrated) (he : E.Blind) (n l : ℕ) :
    flip E.c n l = flip E.c 0 (n+l) := by
  rw [← (E.flip_mean n l).eq,← (E.flip_mean 0 (n+l)).eq]
  apply integral_congr_ae
  filter_upwards [(E.blind_iff h).mp he] with p hp
  simp [powerGap,hp,pow_add]

theorem hard_flip (h : E.Calibrated) (he : E.Hard) (n l : ℕ) :
    flip E.c (n+1) l = flip E.c 1 l := by
  rw [← (E.flip_mean (n+1) l).eq,← (E.flip_mean 1 l).eq]
  apply integral_congr_ae
  filter_upwards [(E.hard_iff h).mp he] with p hp
  rcases hp with hp|hp <;> simp [powerGap,hp]

end ThreeSat.Info.Experiment
