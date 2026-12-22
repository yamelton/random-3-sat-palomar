module
public import ThreeSat.Gain.Flip
import all ThreeSat.Gain.Flip
@[expose] public section


/-! Four joint moments of two pairs of fields, ordinary and refined,
give all coefficients for one variable. -/
open MeasureTheory Filter Finset ThreeSat.Discrete Real ThreeSat.Network
open ThreeSat.Survey ThreeSat.Limits
open scoped Classical Topology NNReal
noncomputable section

namespace ThreeSat.Gain

open ThreeSat.Info

open ThreeSat.Path
open ThreeSat.Upper


def tensor (a : Board) (z : Row Reading) (d : Bool) (i j : ℕ) :=
  absent a.ports a d (model z)^i * absent a.ports a d (Survey.val (prior z))^j

def both (a : Board) (z : Row Reading) (i j m l : ℕ) :=
  tensor a z true i j * tensor a z false m l

theorem factored (a : Board) (z : Row Reading) (i j m l : ℕ) :
    both a z i j m l =
      ∏ t ∈ a.ports, if a.sign t = true then powerGap i j (z t) else powerGap m l (z t) := by
  simp only [both,tensor,Survey.absent,← prod_pow,← prod_mul_distrib]
  apply prod_congr rfl
  intro t _
  cases a.sign t <;> simp [powerGap,model,prior,Survey.val,x]

theorem assessed (a : Board) (z : Row Reading) (i j : ℕ) :
    mixed i j (assess true a z) = paired i j (both a z) := by
  have he : Good true a := by simp [Good]
  have hh (p : Row ℝ) : 1 - charge true a p =
      (1-absent a.ports a true p)*(1-absent a.ports a false p) := by
    simp only [Survey.charge,if_true,Stability.norm]
    ring
  have hp (d : Bool) : Info.flip (tensor a z d) i j =
      (1 - absent a.ports a d (model z))^i * (1-absent a.ports a d (Survey.val (prior z)))^j :=
    flip_pow _ _ _ _
  rw [mixed,tuple_x he,tuple_X he,hh,hh]
  rw [show both a z = fun i j m l => tensor a z true i j * tensor a z false m l from rfl,
    paired_product,hp,hp,mul_pow,mul_pow]
  ring

variable (F : Frame) (P : Law Reading)

theorem gap_E (i j : ℕ) : P.E (powerGap i j) = Info.flip (empirical P).c i j :=
  (P.integral_E _).symm.trans ((empirical P).flip_mean _ _).eq

theorem gap_range (i j : ℕ) : Valid (Info.flip (empirical P).c i j) := by
  rw [← gap_E]
  exact ok_mean P fun p => ok_mul (ok_pow (complement (Xr p)) _)
    (ok_pow (complement (rate_valid _)) _)

theorem site_c (i j : ℕ) :
    (trial F true P).c i j = reassemble (typical F) (Info.flip (empirical P).c) i j := by
  rw [trial,c_empirical,verify,Law.E_bind]
  simp only [Law.E_map,assessed]
  simp_rw [paired_E]
  apply congrArg (paired i j)
  funext u v m l
  simp_rw [factored]
  rw [← gap_E,← gap_E]
  exact Law.E_congr _ fun a => independent a.ports a true P (powerGap u v) (powerGap m l)

theorem site_calibrated (h : (empirical P).Calibrated) :
    (trial F true P).Calibrated := by
  intro l
  rw [← Experiment.c_zero,site_c,site_c]
  exact aligned_pair h.powerGap_eq _ l

theorem site_limit {F : ℕ → Frame} {P : ℕ → Law Reading} {E : Experiment}
    {r : ℝ≥0} (hs : Poisson (fun n => typical (F n)) r)
    (he : Converges (fun n => empirical (P n)) E) :
    Converges (fun n => trial (F n) true (Binary.square (F n) (P n))) (E.site r) := by
  have hm : Converges (fun n => empirical (Binary.square (F n) (P n))) E.warning := by
    intro i j
    simp only [square,Experiment.warning_c]
    exact (he i j).pow 2
  intro i j
  simp only [site_c,Experiment.site_c,iterateMoments,
    ← show E.warning.c = fun n l => E.c n l ^ 2 by funext n l; exact E.warning_c n l]
  exact reassemble_limit hs (fun n => gap_range (Binary.square (F n) (P n))) (flip_limit hm) i j

end ThreeSat.Gain
