module
public import ThreeSat.Stability.Distribution
import all ThreeSat.Stability.Distribution
public import ThreeSat.Mean
import all ThreeSat.Mean
@[expose] public section


open MeasureTheory Set
noncomputable section

namespace ThreeSat.Stability.Data

variable (P : Data)

theorem means_u (j : ℕ) : Mean P.law (fun p => U p ^ j) (moment P.ν j) :=
  ⟨P.int_u j,P.avg_u j⟩

theorem means_v (j : ℕ) : Mean P.ν (fun v => (v:ℝ) ^ j) (moment P.ν j) :=
  ⟨int_message _ _, rfl⟩

theorem mean_field : Mean P.μ (fun x : Factor => (x:ℝ)) (avg P.μ) :=
  ⟨by simpa only [pow_one] using int_factor P.μ 1, rfl⟩

theorem mean_square : Mean P.μ (fun x : Factor => (x:ℝ)^2) (secondMoment P.μ) :=
  ⟨int_factor _ _, rfl⟩

theorem poly (r : Row) : Mean P.law (fun p => r.value p.1 p.2 (U p))
    (r.mean (moment P.ν) (avg P.μ) (secondMoment P.μ)) := by
  have v := P.mean_field
  have z := P.mean_square
  have a₀ := Mean.const P.law (r.c:ℝ)
  have a₁ := a₀.add ((P.means_u 1).scale r.v1)
  have a₂ := a₁.add ((P.means_u 2).scale r.v2)
  have a₃ := a₂.add ((P.means_u 3).scale r.v3)
  have a₄ := a₃.add ((P.means_u 4).scale r.v4)
  have a₅ := a₄.add ((P.means_u 5).scale r.v5)
  have a₆ := a₅.add ((v.fst P.μ).scale r.m10)
  have a₇ := a₆.add ((v.prod v).scale r.m11)
  have a₈ := a₇.add ((z.fst P.μ).scale r.m20)
  have a₉ := a₈.add ((z.prod v).scale r.m21)
  exact (a₉.add ((z.prod z).scale r.m22)).congr (by intro p; unfold Row.value; ring)

theorem estimate [P.Bounds] {r : Row} {f : ℝ → ℝ → ℝ} (h : Majorizes f r)
    (hi : Integrable (fun p => f (U p) (W p)) P.law) :
    (∫ p, f (U p) (W p) ∂P.law) ≤ (r.cost:ℝ) := by
  have hx := Mean.of_int hi
  have hy := P.poly r
  have hle := ((hx.add hx.swap).scale denom).mono (hy.add hy.swap)
    (fun p => h p.1 p.2 p.1.property p.2.property)
  refine le_trans ?_ (r.price_bound P.caps P.fields)
  apply (le_div_iff₀ denom_pos).mpr
  linarith only [hle]

@[fun_prop] theorem term_meas (j : ℕ) :
    Measurable (fun p : ℝ × ℝ => term p.1 p.2 j) := by
  induction j with
  | zero => simp [term]
  | succ j ih => simp only [term]; fun_prop

@[fun_prop] theorem prefix_meas (j : ℕ) :
    Measurable (fun p : ℝ × ℝ => prefixSum p.1 p.2 j) := by
  induction j with
  | zero => simp [prefixSum]
  | succ j ih => simp only [prefixSum]; exact ih.add (term_meas (j+1))

@[fun_prop] theorem B_meas (j : ℕ) : Measurable (fun p : Pair => B j (U p) (W p)) := by
  unfold B
  apply Measurable.add
  · apply Measurable.mul
    · unfold base₁; fun_prop
    · exact (prefix_meas j).comp (show Measurable (fun p : Pair => (U p,d (U p) (W p)))
        by unfold d free; fun_prop)
  · apply Measurable.mul
    · unfold base₂; fun_prop
    · exact (term_meas j).comp (show Measurable (fun p : Pair => (U p,e (U p)))
        by unfold e; fun_prop)

@[fun_prop] theorem C_meas (j : ℕ) : Measurable (fun p : Pair => C j (U p) (W p)) := by
  unfold C base₃ c free
  fun_prop

theorem int_B (j : ℕ) : Integrable (fun p => B j (U p) (W p)) P.law := by
  refine (P.inv_int.const_mul (2/(1-γ))).mono' (B_meas j).aestronglyMeasurable (ae_of_all _ ?_)
  intro p
  rw [Real.norm_eq_abs,abs_of_nonneg ((legal p).B_nonneg _)]
  exact (legal p).B_le j

theorem int_C (j : ℕ) : Integrable (fun p => C j (U p) (W p)) P.law := by
  refine (integrable_const (1/(1-a))).mono' (C_meas j).aestronglyMeasurable (ae_of_all _ ?_)
  intro p
  rw [Real.norm_eq_abs, abs_of_nonneg ((legal p).C_nonneg _)]
  exact (legal p).C_le j

def meanB (j : ℕ) := ∫ p, B j (U p) (W p) ∂P.law
def meanC (j : ℕ) := ∫ p, C j (U p) (W p) ∂P.law

theorem B_mean (j : ℕ) : Mean P.law (fun p => B j (U p) (W p)) (P.meanB j) :=
  ⟨P.int_B _,rfl⟩
theorem C_mean (j : ℕ) : Mean P.law (fun p => C j (U p) (W p)) (P.meanC j) :=
  ⟨P.int_C _,rfl⟩

theorem meanB_nonneg (j : ℕ) : 0 ≤ P.meanB j :=
  (P.B_mean j).nonneg (fun p => (legal p).B_nonneg _)
theorem meanC_nonneg (j : ℕ) : 0 ≤ P.meanC j :=
  (P.C_mean j).nonneg (fun p => (legal p).C_nonneg _)

theorem meanB_le (j : ℕ) : P.meanB j ≤ (28/3)/(1-γ) := by
  have hle := (P.B_mean j).mono ((Mean.of_int P.inv_int).scale (2/(1-γ)))
    (fun p => (legal p).B_le j)
  refine hle.trans ?_
  have h := mul_le_mul_of_nonneg_left P.inv_le (show 0 ≤ 2/(1-γ) by norm_num [γ])
  exact h.trans_eq (by ring)

end ThreeSat.Stability.Data
