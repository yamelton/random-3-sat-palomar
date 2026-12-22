module
public import Unified.QuotientSite
import all Unified.QuotientSite
@[expose] public section


/-! Section 2, passage from the quotient to a positive AV trial. -/
noncomputable section
namespace Unified.Quotient
open Set MeasureTheory
open scoped unitInterval

variable {d : ℕ} {r : ℝ}

/-- The clause cost is a logarithmic integral over a product of d+1 literal draws. -/
theorem clause_cost (d : ℕ) (μ : Literal) :
    C d (moments μ.val) = ∫ x, L x ∂raw (d+1) μ := by
  obtain ⟨hl, hi⟩ := raw_admissible (Nat.succ_pos d) μ
  have he := (log_moment_sum hl hi).tsum_eq
  simp_rw [product_moments] at he
  exact he

namespace Site
variable (F : Site)

/-- The upper-bound implication uses no hypothesis on the selected branch. -/
theorem positive_trial (hd : 0 < d) (hr : 0 < r) (u : Intensity)
    (hs : 0 < F.S u) (hlt : F.quotient d u < r) : 0 < F.trial hd r (F.a u) := by
  let M := F.model hd hr
  have hp : 0 < M.relaxed u := lt_of_not_ge fun h =>
    not_le.mpr hlt ((crossing hd hr hs ((M.regW u).B_nn d)).2.1.mp h)
  exact lt_of_lt_of_le hp (M.improve u).1

theorem nonzero_prod (hd : 0 < d) (hr : 0 < r) (y : Literal) :
    (omega hd r y).val ≠ 0 ↔ moments y.val ≠ 0 := by
  have hz : moments (0 : Measure I) = 0 := by funext n; simp [moments]
  constructor
  · intro hn he
    apply hn
    apply moments_determinate (omega hd r y).property.2.1 (by simp)
    rw [omega_moments hd hr, he, hz]
    funext n
    simp [mass, zero_pow hd.ne']
  · intro hn he
    apply hn
    have e := omega_moments hd hr y
    rw [he, hz] at e
    funext n
    have h := (moments_regular y.property.2.1 y.property.2.2).nn n
    have h' := best_mass hd hr h
    rw [show mass d r (moments y.val n) = 0 from (congrFun e n).symm] at h'
    rw [← h']
    simp [best, Real.zero_rpow (by positivity : (d : ℝ)⁻¹ ≠ 0)]

/-- Event equality at a fixed density, allowing even an unattained infimum.
The positive-moment test on a literal law excludes the all-zero literal. -/
theorem firstzero (hd : 0 < d) (hr : 0 < r)
    (hs : ∀ u : Intensity, 0 < F.S u ↔ u.val ≠ 0) :
    (∃ u : Intensity, u.val ≠ 0 ∧ F.quotient d u ≤ r) ↔
    (∃ y : Literal, moments y.val ≠ 0 ∧ 0 ≤ F.trial hd r y) := by
  let M := F.model hd hr
  constructor
  · rintro ⟨u, hu, ht⟩
    have hp := (hs u).mpr hu
    have h : 0 ≤ M.relaxed u := (crossing hd hr hp ((M.regW u).B_nn d)).1.mpr ht
    refine ⟨F.a u, ?_, h.trans (M.improve u).1⟩
    intro he
    have hb := F.tangent u (omega hd r (F.a u))
    simp [Dterm, he] at hb
    exact (nonzero_prod hd hr (F.a u)).mp
      ((hs _).mp (hp.trans_le hb)) he
  · rintro ⟨y, hy, ht⟩
    have h := (nonzero_prod hd hr y).mpr hy
    refine ⟨omega hd r y, h, ?_⟩
    have hc := (crossing hd hr ((hs _).mpr h) ((M.regW (M.prod y)).B_nn d)).1
    exact hc.mp (show 0 ≤ M.relaxed (M.prod y) by rw [M.product_score]; exact ht)

end Site
end Unified.Quotient
