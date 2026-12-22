module
public import SPAnalysis.GramMoments
import all SPAnalysis.GramMoments
public import SPAnalysis.Intervals
import all SPAnalysis.Intervals
public import GlobalAudit.GramData
import all GlobalAudit.GramData
@[expose] public section


noncomputable section
open MeasureTheory Set SurveyPropagation.Fourier
namespace SPA.Global

private theorem rowEntry {w : ℕ} (f : Fin w → ℤ) (r : Fin w) :
    (Vector.ofFn f).get r = f r := by simp [Vector.get] <;> rfl

theorem momentRow_value (j w : ℕ) (r : Fin w) :
    (momentRow j w).get r = gramNumerator j r.val := by
  induction j generalizing w with
  | zero => simp [momentRow, gramNumerator, Vector.get]
  | succ j ih =>
    rw [momentRow, rowEntry]
    simp only [ih, gramNumerator]

private theorem moment_table_value (n dim : ℕ) (j : Fin (dim+1)) :
    (evenMoments n dim)[j.val]! =
      let m := if n=0 then 2 else n
      let c : ℤ := if n=0 then 4 else 2
      rat (c * gramNumerator j.val m) (m * 2^(m+2*j.val)) := by
  unfold evenMoments
  simp [j.isLt, momentRow_value]

/-- The actual dyadic table supplied to the Gram calculation encloses
the integral of every even monomial against its positive-frequency weight. -/
theorem checked_even_moment (n dim : ℕ) (hn : 0 < n) (j : Fin (dim+1)) :
    ((evenMoments n dim)[j.val]!).Contains
      (∫ t in Ioi (0:ℝ), t^(2*j.val)*density n t) := by
  rw [moment_table_value, even_half_moment _ _ hn]
  simp only [if_neg hn.ne']
  have hp : 0 < (n:ℤ) := by exact_mod_cast hn
  have hd : 0 < (n:ℤ)*2^(n+2*j.val) := by positivity
  convert! I.contains_rat (2*gramNumerator j.val n) _ hd using 1
  push_cast
  ring

/-- At frequency zero the code uses the continuous weight t² g₀. -/
theorem checked_even_zero_moment (dim : ℕ) (j : Fin (dim+1)) :
    ((evenMoments 0 dim)[j.val]!).Contains
      (∫ t in Ioi (0:ℝ), t^(2*j.val)*(t^2*density 0 t)) := by
  rw [moment_table_value, even_zero_moment]
  simp only [if_true]
  have hd : 0 < (2:ℤ)*2^(2+2*j.val) := by positivity
  convert! I.contains_rat (4*gramNumerator j.val 2) _ hd using 1
  push_cast
  ring

end SPA.Global
