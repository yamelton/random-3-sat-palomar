module
public import ThreeSat.Stencil.Identity
import all ThreeSat.Stencil.Identity
public import ThreeSat.Stencil.Tail
import all ThreeSat.Stencil.Tail
@[expose] public section


/-! Interpolation with an absolute error, scalar or in Euclidean norm. -/
open Set Filter Finset Real Metric
open scoped Classical Topology
noncomputable section

namespace ThreeSat.Stencil

open ThreeSat.Quadrature
set_option exponentiation.threshold 1024

structure Model (f : ℝ → ℝ) : Prop where
  extendsRe : ∃ F : ℂ → ℂ, DifferentiableOn ℂ F (closedBall 0 1) ∧
    (∀ z ∈ closedBall (0:ℂ) 1, ‖F z‖ ≤ B) ∧ (∀ x : ℝ, (F x).re = f x)

variable {f : ℝ → ℝ} {x δ : ℝ}

theorem weigh {α : Type*} (s : Finset α) (w y : α → ℝ)
    (hw : ∀ i ∈ s, 0 ≤ w i) :
    (∑ i ∈ s, w i*y i)^2 ≤ (∑ i ∈ s, w i)*(∑ i ∈ s, w i * y i^2) := by
  convert sum_mul_sq_le_sq_mul_sq s (fun i => √(w i)) (fun i => √(w i)*y i) using 1
  · congr 1
    refine sum_congr rfl fun i hi => ?_
    rw [← mul_assoc,Real.mul_self_sqrt (hw _ hi)]
  · congr 1
    · exact sum_congr rfl fun i hi => (Real.sq_sqrt (hw _ hi)).symm
    · exact sum_congr rfl fun i hi => by rw [mul_pow,Real.sq_sqrt (hw _ hi)]

theorem control (hx : |x| ≤ 1/240) (hf : ∀ i ∈ range size, |f (loc i)| ≤ δ)
    (hd : 0 ≤ δ) : |∑ i ∈ range size, row x i * f (loc i)| ≤ 6*δ := by
  refine (abs_sum_le_sum_abs _ _).trans (le_trans ?_ (mul_le_mul_of_nonneg_right (bound hx) hd))
  rw [sum_mul]
  exact sum_le_sum fun i hi => by rw [abs_mul]; exact mul_le_mul_of_nonneg_left (hf i hi) (abs_nonneg _)

theorem Model.error (h : Model f) (hx : |x| ≤ 1/240) :
    |f x - ∑ i ∈ range size, row x i * f (loc i)| ≤ 7*ε := by
  obtain ⟨F,hd,hf,hr⟩ := h.extendsRe
  obtain ⟨c,hc⟩ := tail hd hf
  let g (t : ℝ) := f t - ∑ j ∈ range size, c j*t^j
  have he (t : ℝ) (ht : |t| ≤ window) : |g t| ≤ ε := by
    simpa only [hr] using hc t ht
  have hb := control (f:=g) hx (fun _ hi => he _ (loc_abs hi)) (by norm_num [ε])
  have ha := he x (hx.trans (by norm_num [window]))
  rw [show f x - _ = g x - ∑ i ∈ range size, row x i * g (loc i) from
    (show f x - ∑ i ∈ range size, row x i * f (loc i) = _ by
      simp only [g,mul_sub,sum_sub_distrib,polynomial]; ring)]
  exact (abs_sub _ _).trans ((add_le_add ha hb).trans (by linarith))

theorem Model.scalar (h : Model f) (hx : |x| ≤ 1/240)
    (hf : ∀ i ∈ range size, |f (loc i)| ≤ δ) (hd : 0 ≤ δ) :
    |f x| ≤ 6*δ+7*ε := by
  have hh := h.error hx
  exact (abs_le.mpr ⟨by linarith only [(abs_le.mp hh).1,(abs_le.mp (control hx hf hd)).1],
    by linarith only [(abs_le.mp hh).2,(abs_le.mp (control hx hf hd)).2]⟩)

theorem Model.square (h : Model f) (hx : |x| ≤ 1/240) :
    f x^2 ≤ 12*(∑ i ∈ range size, |row x i| * f (loc i)^2) + 98*ε^2 := by
  have hw := (weigh (range size) (fun i => |row x i|) (fun i => |f (loc i)|)
    (fun _ _ => abs_nonneg _)).trans (mul_le_mul_of_nonneg_right (bound hx)
      (sum_nonneg fun _ _ => by positivity))
  simp only [sq_abs,← abs_mul] at hw
  let v := ∑ i ∈ range size, row x i * f (loc i)
  have he : |f x - v| ≤ 7*ε := h.error hx
  have hu : v^2 ≤ _ := (le_of_eq (sq_abs v).symm).trans
    ((pow_le_pow_left₀ (abs_nonneg _) (abs_sum_le_sum_abs _ _) 2).trans hw)
  have hh := pow_le_pow_left₀ (abs_nonneg _) he 2
  rw [sq_abs] at hh
  linarith only [hu,hh,sq_nonneg (f x-2*v)]

theorem vector {α : Type*} {s : Finset α} {g : α → ℝ → ℝ}
    (h : ∀ j ∈ s, Model (g j)) (hx : |x| ≤ 1/240)
    (hf : ∀ i ∈ range size, ∑ j ∈ s, (g j (loc i))^2 ≤ δ^2) :
    ∑ j ∈ s, (g j x)^2 ≤ 72*δ^2 + s.card*(98*ε^2) := by
  apply (sum_le_sum (fun j hj => (h j hj).square hx)).trans
  rw [sum_add_distrib,← mul_sum,sum_comm,sum_const,nsmul_eq_mul]
  apply add_le_add_right
  simp only [← mul_sum]
  have hw := (sum_le_sum fun i hi => mul_le_mul_of_nonneg_left (hf i hi)
    (abs_nonneg (row x i))).trans_eq (sum_mul _ _ _).symm
  have hu := hw.trans (mul_le_mul_of_nonneg_right (bound hx) (sq_nonneg _))
  linarith only [hu]

end ThreeSat.Stencil
