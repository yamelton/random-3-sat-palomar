module
public import Direct.Clause
import all Direct.Clause
@[expose] public section


/-! The finite binomial transform sends the powers of x to the powers
of 1-x. Multiplication by another moment sequence preserves positivity
for these tests. This lets us keep only one added Poisson warning. -/
open MeasureTheory Set Filter Finset
open scoped NNReal Classical Topology
noncomputable section

namespace Random3SAT.Optimal

open ThreeSat.Upper (moments row response signMoment gapMoment)
open Random3SAT.Direct
open ThreeSat (Mean)


open ThreeSat.Upper (row_mul row_pow integral_row)

def Positive (f : ℕ → ℝ) : Prop :=
  ∀ x ∈ Icc (0:ℝ) 1, ∀ k, 0 ≤ row k (fun j => x^j * f j)

def Preserves (g : ℕ → ℝ) : Prop :=
  ∀ f, Positive f → Positive (fun j => f j * g j)

theorem row_add (k : ℕ) (f g : ℕ → ℝ) :
    row k (fun j => f j + g j) = row k f + row k g := by
  simp only [row, mul_add, Finset.sum_add_distrib]

theorem row_sub (k : ℕ) (f g : ℕ → ℝ) :
    row k (fun j => f j - g j) = row k f - row k g := by
  simp only [row, mul_sub, Finset.sum_sub_distrib]

namespace Preserves

variable {u v : ℕ → ℝ}

theorem one : Preserves (fun _ => 1) :=
  fun f hf => by simpa using hf

theorem add (hu : Preserves u) (hv : Preserves v) :
    Preserves (fun j => u j + v j) := by
  intro f hf x hx k
  simp only [mul_add, row_add]
  exact add_nonneg (hu f hf x hx k) (hv f hf x hx k)

theorem scale (hu : Preserves u) {c : ℝ} (hc : 0 ≤ c) :
    Preserves (fun j => c * u j) := by
  intro f hf x hx k
  simp only [mul_left_comm _ c, row_mul]
  exact mul_nonneg hc (hu f hf x hx k)

theorem mul (hu : Preserves u) (hv : Preserves v) :
    Preserves (fun j => u j * v j) := by
  intro f hf
  simp_rw [← mul_assoc]
  exact hv _ (hu _ hf)

theorem pow (hu : Preserves u) (n : ℕ) : Preserves (fun j => u j^n) := by
  induction n with
  | zero => simpa using one
  | succ n ih =>
    simp_rw [pow_succ]
    exact ih.mul hu

theorem nonneg (hu : Preserves u) (k : ℕ) : 0 ≤ row k u := by
  have hp : Positive (fun _ => 1) := by
    intro x hx l
    simp only [mul_one,row_pow]
    exact pow_nonneg (sub_nonneg.mpr hx.2) _
  simpa using hu _ hp 1 (by simp) k

theorem series {a : ℕ → ℕ → ℝ} (ha : ∀ n, Preserves (a n))
    (hs : ∀ j, HasSum (fun n => a n j) (u j)) : Preserves u := by
  intro f hf x hx k
  have h : HasSum (fun n => row k (fun j => x^j * (f j * a n j)))
      (row k (fun j => x^j * (f j * u j))) := by
    unfold row
    exact hasSum_sum (fun j _ => (((hs j).mul_left (f j)).mul_left (x^j)).mul_left _)
  exact HasSum.nonneg (fun n => ha n f hf x hx k) h

theorem of_mean {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω}
    {y : Ω → ℝ} (hy : ∀ p, y p ∈ Icc (0:ℝ) 1)
    (hu : ∀ j : ℕ, Mean μ (fun p => y p ^ j) (u j)) : Preserves u := by
  intro f hf x hx k
  have hi (j : ℕ) := ((hu j).integrable.const_mul (f j)).const_mul (x^j)
  have he := integral_row (μ:=μ) (f:=fun p j => x^j * (f j * y p^j))
    hi k
  simp_rw [integral_const_mul, (hu _).eq] at he
  rw [← he]
  apply integral_nonneg
  intro p
  have h := hf (x*y p) ⟨mul_nonneg hx.1 (hy p).1, mul_le_one₀ hx.2 (hy p).1 (hy p).2⟩ k
  simpa only [mul_pow,mul_assoc,mul_comm (y p ^ _)] using! h

end Preserves
end Random3SAT.Optimal
