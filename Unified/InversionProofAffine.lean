module
public import Unified.MellinInversion
import all Unified.MellinInversion
@[expose] public section


/-! The terms annihilated by two centered insertions. Their coefficients
can depend arbitrarily on both priors. Endpoints of the reports are allowed. -/
noncomputable section
namespace Stationarity.PoissonMix.Inversion
open MeasureTheory Set Filter Signs AddClause
open scoped ComplexConjugate Topology

def A (z : Pair) : ℝ := 1 - (z.1.2:ℝ)
def B (z : Pair) : ℝ := 1 - (z.2.2:ℝ)
def E (x : ℝ) := x * Real.log x

theorem E_mul (a b : ℝ) : E (a*b) = a*E b + b*E a := by
  by_cases ha : a = 0
  · simp [ha,E]
  by_cases hb : b = 0
  · simp [hb,E]
  unfold E
  rw [Real.log_mul ha hb]
  ring

def null (f : Pair → ℝ) : Prop := ∀ p q z, project q (project p f) z = 0

theorem project_add (p : Square) (f g : Pair → ℝ) :
    project p (fun z => f z + g z) = fun z => project p f z + project p g z := by
  funext z
  simp only [project,center,both]
  ring

theorem null.add {f g : Pair → ℝ} (hf : null f) (hg : null g) :
    null (fun z => f z + g z) := by
  intro p q z
  simp only [project_add,hf p q z,hg p q z,add_zero]

def lin (c a b d : Square → ℝ) (z : Pair) :=
  c (pri z) + a (pri z)*A z + b (pri z)*B z + d (pri z)*A z*B z

def logPart (a b c d : Square → ℝ) (z : Pair) :=
  a (pri z)*E (A z) + b (pri z)*E (B z) + c (pri z)*B z*E (A z) + d (pri z)*A z*E (B z)

def L (p x : Square) : Square := ((glue (p,(x.1,0))).1,x.2)
def R (p x : Square) : Square := (x.1,(glue (p,(x.2,0))).1)

theorem lin_zero (c a b d : Square → ℝ) (p : Square) (z : Pair) :
    project p (lin c a b d) z = 0 := by
  simp [project,center,both,lin,A,B,pri,merge,glue,flipPair,pairProduct,flipUnit]
  ring

theorem lin_null (c a b d : Square → ℝ) : null (lin c a b d) := by
  intro p q z
  rw [funext (lin_zero c a b d p)]
  simp [project,center,both]

theorem log_first (a b c d : Square → ℝ) (p : Square) :
    project p (logPart a b c d) = lin (fun _ => 0)
      (fun x => a (L p x) * E (1-p.2) / 2)
      (fun x => b (R p x) * E (1-p.2) / 2)
      (fun x => (c (L p x) + d (R p x)) * E (1-p.2) / 2) := by
  funext z
  have h0 : E 0 = 0 := by simp [E]
  have h1 : E 1 = 0 := by simp [E]
  simp [project,center,both,lin,logPart,L,R,A,B,pri,merge,glue,flipPair,pairProduct,
    flipUnit,E_mul,h0,h1]
  ring

theorem log_null (a b c d : Square → ℝ) : null (logPart a b c d) := by
  intro p q z
  rw [log_first,lin_zero]


end Stationarity.PoissonMix.Inversion
