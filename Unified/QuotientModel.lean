module
public import Unified.QuotientSeries
import all Unified.QuotientSeries
@[expose] public section


/-!
Proposition 2.1 of the all-k manuscript. Abstract intensity and literal law spaces allow
the zero law. The analytic input is the site tangent along the one comparison direction.
The exponent, optimized scores and tangent series are calculated here.
-/
noncomputable section
namespace Unified.Quotient

variable {d : ℕ} {r S : ℝ} {w v x : Seq}

/-- The product moments make the tangent correction identically zero at equal inputs. -/
lemma expand_J (d : ℕ) (r S : ℝ) (hw : Regular w) (hv : Regular v)
    (hx : Regular x) (hprod : v = mass d r ∘ x) :
    J d r S w x = Gamma d r S x + 2 * ∑' n, Dterm w v x n := by
  have he : Jterm d r w x = fun n => (-(d : ℝ) * r) * Cterm d x n + 2 * Dterm w v x n := by
    funext n
    rw [hprod]
    simp only [Function.comp_apply, Jterm, Cterm, Dterm, cost, mass, pow_succ]
    ring
  rw [J, he, ((hx.C_sm d).mul_left (-(d : ℝ) * r)).tsum_add
      ((hw.D_sm hv hx).mul_left 2), tsum_mul_left, tsum_mul_left]
  unfold Gamma C
  ring

/-- Inputs for the application of Proposition 2.1. The index n is moment n + 1.
The tangent is required only from an intensity to the product built from its output. -/
structure Model (d : ℕ) (r : ℝ) (Ω Ξ : Type*) where
  hd : 0 < d
  hr : 0 < r
  W : Ω → Seq
  X : Ξ → Seq
  site : Ω → ℝ
  output : Ω → Ξ
  prod : Ξ → Ω
  regW : ∀ u, Regular (W u)
  regX : ∀ y, Regular (X y)
  product : ∀ y, W (prod y) = mass d r ∘ X y
  determinate : Function.Injective W
  tangent : ∀ u, site u + 2 * (∑' n, Dterm (W u) (W (prod (output u))) (X (output u)) n)
      ≤ site (prod (output u))

namespace Model

variable {Ω Ξ : Type*} (M : Model d r Ω Ξ)

def relaxed (u : Ω) : ℝ := G d r (M.site u) (M.W u)
def trial (y : Ξ) : ℝ := Gamma d r (M.site (M.prod y)) (M.X y)
def update (y : Ξ) : Ξ := M.output (M.prod y)
def R (u : Ω) : ℝ := ratio d (M.site u) (B d (M.W u))

theorem product_score (y : Ξ) : M.relaxed (M.prod y) = M.trial y := by
  have he : best d r ∘ M.W (M.prod y) = M.X y := by
    rw [M.product y]
    funext n
    exact best_mass M.hd M.hr ((M.regX y).nn n)
  rw [relaxed, attained M.hd M.hr (M.regW _), he,
    expand_J d r _ (M.regW _) (M.regW _) (M.regX _) (M.product y)]
  simp [Dterm, trial]

/-- Recovering the moment constraints uses only injectivity for the intensity. -/
theorem coordinate_iff (u : Ω) (y : Ξ) :
    M.X y = best d r ∘ M.W u ↔ u = M.prod y := by
  constructor
  · intro h
    apply M.determinate
    rw [M.product y, h]
    funext n
    exact (mass_best M.hd M.hr ((M.regW u).nn n)).symm
  · rintro rfl
    rw [M.product y]
    funext n
    exact (best_mass M.hd M.hr ((M.regX y).nn n)).symm

/-- Equation (improve), including the exact equality criterion. -/
theorem improve (u : Ω) :
    M.relaxed u ≤ M.trial (M.output u) ∧
    (M.relaxed u = M.trial (M.output u) ↔ u = M.prod (M.output u)) := by
  have ho := optimize M.hd M.hr (M.regW u) (M.regX (M.output u)).nn
    ((M.regW u).J_sm (M.regX (M.output u)) d r) (M.site u)
  have hc : J d r (M.site u) (M.W u) (M.X (M.output u)) ≤ M.trial (M.output u) := by
    rw [expand_J d r _ (M.regW _) (M.regW _) (M.regX _) (M.product (M.output u))]
    unfold trial Gamma
    linarith only [M.tangent u]
  refine ⟨le_trans ho.1 hc, ?_, ?_⟩
  · intro e
    exact (M.coordinate_iff u _).mp (ho.2.mp (le_antisymm ho.1 (hc.trans e.ge)))
  · intro h
    rw [← M.product_score, ← h]

/-- Proposition 2.1, with extended-real suprema (no boundedness required). -/
theorem exact_sup :
    (⨆ u : Ω, (M.relaxed u : EReal)) = ⨆ y : Ξ, (M.trial y : EReal) := by
  refine le_antisymm (iSup_le fun u => le_iSup_of_le (M.output u) ?_)
    (iSup_le fun y => le_iSup_of_le (M.prod y) ?_)
  · exact EReal.coe_le_coe_iff.mpr (M.improve u).1
  · rw [M.product_score]

/-- A maximizing intensity must be self-consistent, at either sign of the maximum. -/
theorem maximizing {u : Ω} (hmax : ∀ v, M.relaxed v ≤ M.relaxed u) :
    u = M.prod (M.output u) ∧ M.update (M.output u) = M.output u ∧
    M.trial (M.output u) = M.relaxed u := by
  have H := hmax (M.prod (M.output u))
  rw [M.product_score] at H
  have eq := le_antisymm (M.improve u).1 H
  have e := (M.improve u).2.mp eq
  exact ⟨e, congrArg M.output e.symm, eq.symm⟩

/-- Minimization at positive site cost. A zero-cost intensity, including the empty
intensity, is allowed in the comparison without assigning it a positive quotient. -/
theorem minimizing {u : Ω} (hs : 0 < M.site u) (hr : r = M.R u)
    (hmin : ∀ v, 0 < M.site v → M.R u ≤ M.R v) :
    u = M.prod (M.output u) ∧ M.update (M.output u) = M.output u ∧
    M.trial (M.output u) = 0 := by
  have hz : M.relaxed u = 0 :=
    (crossing M.hd M.hr hs ((M.regW u).B_nn d)).2.2.mpr hr
  have hmax (v : Ω) : M.relaxed v ≤ M.relaxed u := by
    rw [hz]
    rcases lt_or_ge 0 (M.site v) with h | h
    · exact (crossing M.hd M.hr h ((M.regW v).B_nn d)).2.1.mpr
        (hr.le.trans (hmin v h))
    · have hp : 0 ≤ coeff d r :=
        mul_nonneg (scale_pos M.hd).le (Real.rpow_nonneg M.hr.le _)
      exact sub_nonpos.mpr (h.trans (mul_nonneg hp ((M.regW v).B_nn d)))
  obtain ⟨h, hf, he⟩ := M.maximizing hmax
  exact ⟨h, hf, he.trans hz⟩

end Model
end Unified.Quotient
