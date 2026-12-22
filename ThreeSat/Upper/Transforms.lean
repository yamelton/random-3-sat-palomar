module
public import ThreeSat.Upper.Moments
import all ThreeSat.Upper.Moments
@[expose] public section


/-! Finite transforms for the first H terms of the softened logarithm, expressed
in terms of products of powers. The two binomial indices refer to opposite signs. -/

open Real Finset OAI.DilutedSpinGlass MeasureTheory
noncomputable section

namespace ThreeSat.Upper

def signedChoose (k j : ℕ) : ℝ := (-1)^j * (k.choose j : ℝ)

def row (k : ℕ) (g : ℕ → ℝ) : ℝ :=
  ∑ j ∈ range (k+1), signedChoose k j * g j

def rect (k : ℕ) (g : ℕ → ℕ → ℝ) : ℝ :=
  row k (fun j => row k (g j))

def cut (a : ℝ) (H : ℕ) (g : ℕ → ℝ) : ℝ :=
  ∑ i ∈ range H, coeff a i * g (i+1)

def siteCut (a : ℝ) (H : ℕ) (g : ℕ → ℕ → ℝ) : ℝ :=
  cut a H (fun k => rect k g)

theorem row_pow (k : ℕ) (x : ℝ) :
    row k (fun i => x^i) = (1-x)^k := by
  rw [show 1-x = (-1)*x+1 by ring, add_pow]
  apply sum_congr rfl
  intro i _
  rw [signedChoose, mul_pow, one_pow]
  ring

theorem row_mul (k : ℕ) (c : ℝ) (f : ℕ → ℝ) :
    row k (fun j => c * f j) = c * row k f := by
  simp only [row, Finset.mul_sum, mul_left_comm]

theorem row_mul' (k : ℕ) (f : ℕ → ℝ) (c : ℝ) :
    row k (fun j => f j * c) = row k f * c := by
  simp only [row, Finset.sum_mul, mul_assoc]

theorem rect_prod (k : ℕ) (f g : ℕ → ℝ) :
    rect k (fun i j => f i * g j) = row k f * row k g := by
  simp_rw [rect, row_mul, row_mul']

theorem rect_pow (k : ℕ) (x y : ℝ) :
    rect k (fun i j => x^i * y^j) = ((1-x)*(1-y))^k := by
  rw [rect_prod k (fun i => x^i) (fun j => y^j), row_pow, row_pow, mul_pow]

theorem cut_le {a x : ℝ} (ha : 0 ≤ a) (hx : x ∈ Set.Icc (0 : ℝ) 1) (H : ℕ) :
    cut a H (fun i => x^i) ≤ loss a x := by
  exact sum_le_hasSum _ (fun j _ => mul_nonneg (coeff_nonneg ha j) (pow_nonneg hx.1 _))
    (loss_series ha hx)

theorem siteCut_le {a x y : ℝ} (ha : 0 ≤ a) (hxy : (1-x)*(1-y) ∈ Set.Icc (0 : ℝ) 1)
    (H : ℕ) :
    siteCut a H (fun i j => x^i * y^j) ≤ loss a ((1-x)*(1-y)) := by
  simp_rw [siteCut, rect_pow]
  exact cut_le ha hxy H

theorem siteCut_expect {Ω : Type*} [Fintype Ω] (P : FiniteLaw Ω) (a : ℝ) (H : ℕ)
    (f : Ω → ℕ → ℕ → ℝ) :
    P.expect (fun x => siteCut a H (f x)) =
      siteCut a H (fun j k => P.expect (fun x => f x j k)) := by
  simp only [siteCut, cut, rect, row, FiniteLaw.expect_sum, FiniteLaw.expect_mul_left]

section
variable {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω}

theorem integrable_row {f : Ω → ℕ → ℝ} (h : ∀ i, Integrable (fun x => f x i) μ)
    (k : ℕ) : Integrable (fun x => row k (f x)) μ :=
  integrable_finset_sum _ (fun i _ => (h i).const_mul _)

theorem integral_row {f : Ω → ℕ → ℝ} (h : ∀ i, Integrable (fun x => f x i) μ)
    (k : ℕ) :
    (∫ x, row k (f x) ∂μ) = row k (fun i => ∫ x, f x i ∂μ) := by
  unfold row
  rw [integral_finset_sum _ (fun i _ => (h i).const_mul _)]
  simp_rw [integral_const_mul]

theorem integrable_rect {f : Ω → ℕ → ℕ → ℝ}
    (h : ∀ i j, Integrable (fun x => f x i j) μ) (k : ℕ) :
    Integrable (fun x => rect k (f x)) μ :=
  integrable_row (f := fun x j => row k (f x j)) (fun j =>
    integrable_row (f := fun x => f x j) (h j) k) k

theorem integral_rect {f : Ω → ℕ → ℕ → ℝ}
    (h : ∀ i j, Integrable (fun x => f x i j) μ) (k : ℕ) :
    (∫ x, rect k (f x) ∂μ) = rect k (fun i j => ∫ x, f x i j ∂μ) := by
  unfold rect
  rw [integral_row (f := fun x j => row k (f x j)) (fun j =>
    integrable_row (f := fun x => f x j) (h j) k)]
  congr 1
  funext j
  exact integral_row (f := fun x => f x j) (h j) k

theorem integrable_siteCut {f : Ω → ℕ → ℕ → ℝ}
    (h : ∀ i j, Integrable (fun x => f x i j) μ) (a : ℝ) (H : ℕ) :
    Integrable (fun x => siteCut a H (f x)) μ :=
  integrable_finset_sum (range H) (fun i _ => (integrable_rect h (i+1)).const_mul (coeff a i))

theorem integral_siteCut {f : Ω → ℕ → ℕ → ℝ}
    (h : ∀ i j, Integrable (fun x => f x i j) μ) (a : ℝ) (H : ℕ) :
    (∫ x, siteCut a H (f x) ∂μ) = siteCut a H (fun i j => ∫ x, f x i j ∂μ) := by
  unfold siteCut cut
  rw [integral_finset_sum _ (fun i _ => (integrable_rect h (i+1)).const_mul _)]
  simp_rw [integral_const_mul, integral_rect h]

end
end ThreeSat.Upper
