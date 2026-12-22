module
public import ThreeSat.Path.Operator
import all ThreeSat.Path.Operator
@[expose] public section


/-! A contracting upper bound on the iterates of every nonnegative
measurable test below the control. The control itself uses the witness
weight and is only needed pointwise. -/

open MeasureTheory Set ThreeSat.Stability ThreeSat.Tree
noncomputable section

namespace ThreeSat.Path

variable {P : Process} {f g a b : Test}

theorem Bound.add (h : Bound P f a) (k : Bound P g b) :
    Bound P (fun s => f s+g s) (fun s => a s+b s) := by
  intro s
  obtain ⟨x,u,hx,h₁,h₂⟩ := h s
  obtain ⟨y,v,hy,h₃,h₄⟩ := k s
  refine ⟨_,_,hx.add hy,fun z => ?_,?_⟩
  · unfold terms at *
    linarith only [h₁ z,h₃ z]
  rw [mul_add]
  exact add_le_add h₂ h₄

theorem Bound.scale (h : Bound P f a) {c : ℝ} (hc : 0 ≤ c) :
    Bound P (fun s => c*f s) (fun s => c*a s) := by
  intro s
  obtain ⟨x,u,hx,h₁,h₂⟩ := h s
  refine ⟨_,_,hx.scale c,fun z => ?_,?_⟩
  · unfold terms
    rw [← mul_add]
    exact mul_le_mul_of_nonneg_left (h₁ z) hc
  rw [mul_left_comm]
  exact mul_le_mul_of_nonneg_left h₂ hc

theorem Bound.trans (h : Bound P f a) (he : ∀ s, a s ≤ b s) : Bound P f b := by
  intro s
  obtain ⟨x,u,hx,h₁,h₂⟩ := h s
  exact ⟨x,u,hx,h₁,h₂.trans (he s)⟩

def scale (P : Process) (δ : ℝ) := 140*(5+δ⁻¹)/(1-P.ctrl.speed)
def speed (P : Process) : ℝ := (1+P.ctrl.speed)/2
def control (P : Process) (δ : ℝ) (s : Couple) :=
  scale P δ * cost P s + odds s + radial s
def envelope (s : Couple) := invGap s.1 + invGap s.2
def factor (P : Process) (δ : ℝ) := scale P δ * P.ctrl.K

theorem scale_ge (P : Process) {δ : ℝ} (hδ : 0 < δ) : 1 ≤ scale P δ := by
  rw [scale, le_div_iff₀ (sub_pos.mpr P.ctrl.maxSpeed)]
  linarith only [inv_pos.mpr hδ, P.ctrl.speed_pos]

theorem scale_pos (P : Process) {δ : ℝ} (hδ : 0 < δ) : 0 < scale P δ :=
  lt_of_lt_of_le one_pos (scale_ge P hδ)

theorem factor_pos (P : Process) {δ : ℝ} (hδ : 0 < δ) : 0 < factor P δ :=
  mul_pos (scale_pos P hδ) P.ctrl.Kpos

theorem speed_pos (P : Process) : 0 < speed P := by
  unfold speed
  linarith only [P.ctrl.speed_pos]

theorem speed_lt (P : Process) : speed P < 1 := by
  unfold speed
  linarith only [P.ctrl.maxSpeed]

theorem speed_half (P : Process) : 1 ≤ 2*speed P := by
  unfold speed
  linarith only [P.ctrl.speed_pos]

theorem control_dominates (P : Process) {δ : ℝ} (hδ : 0 < δ) (s : Couple) :
    cost P s + odds s + radial s ≤ control P δ s :=
  add_le_add_right (add_le_add_right (le_mul_of_one_le_left (cn P s) (scale_ge P hδ)) _) _

theorem control_nonneg (P : Process) {δ : ℝ} (hδ : 0 < δ) (s : Couple) :
    0 ≤ control P δ s :=
  le_trans (add_nonneg (add_nonneg (cn P s) (on s)) (rn s)) (control_dominates P hδ s)

theorem control_upper (P : Process) {δ : ℝ} (hδ : 0 < δ) (s : Couple) :
    control P δ s ≤ (factor P δ + 2)*envelope s := by
  have hr : radial s ≤ envelope s :=
    (radial_upper s).trans ((il s.1).trans (le_add_of_nonneg_right (ip _).le))
  have hc : cost P s ≤ P.ctrl.K * envelope s := cost_upper P s
  have ho : odds s ≤ envelope s := odds_upper s
  unfold control factor
  linarith only [hr,ho,mul_le_mul_of_nonneg_left hc (scale_pos P hδ).le]

theorem op_control {δ : ℝ} (hδ : 0 < δ) (hw : weakAvg P δ ≤ 3/40) :
    Bound P (control P δ) (fun s => speed P*control P δ s) := by
  refine ((((op_cost P).scale (scale_pos P hδ).le).add (op_odds P)).add
    (op_radial P hδ hw)).trans ?_
  intro s
  have he : scale P δ * (speed P - P.ctrl.speed) = 140 + 70*(3+δ⁻¹) := by
    have hn := (sub_pos.mpr P.ctrl.maxSpeed).ne'
    unfold scale speed
    field_simp
    ring
  have hg : q ≤ speed P := P.ctrl.minSpeed.trans (by
    unfold speed
    linarith only [P.ctrl.maxSpeed])
  unfold control
  linarith only [congrArg (fun y : ℝ => y * cost P s) he,
    mul_le_mul_of_nonneg_right hg (rn s),mul_nonneg (speed_pos P).le (on s)]

theorem op_sub {δ c : ℝ} (hδ : 0 < δ) (hw : weakAvg P δ ≤ 3/40)
    (hc : 0 ≤ c) (hf : Measurable f) (hn : ∀ s, 0 ≤ f s)
    (hu : ∀ s, f s ≤ c*control P δ s) (s : Couple) :
    op P f s ≤ c*speed P*control P δ s := by
  obtain ⟨x,u,hx,h₁,h₂⟩ := ((op_control hδ hw).scale hc) s
  refine (of_mean P hf hn s hx (fun z => (add_le_add (hu _) (hu _)).trans (h₁ z)) ?_).2
  rw [mul_assoc c]
  exact h₂

theorem op_positive (P : Process) (hn : ∀ s, 0 ≤ f s) (s : Couple) : 0 ≤ op P f s :=
  mul_nonneg (by positivity) (integral_nonneg (terms_n hn s))

theorem iterate_test (P : Process) {δ c : ℝ} (hδ : 0 < δ) (hw : weakAvg P δ ≤ 3/40)
    (hc : 0 ≤ c) (hf : Measurable f) (hn : ∀ s, 0 ≤ f s)
    (hu : ∀ s, f s ≤ c*control P δ s) (n : ℕ) :
    Measurable ((op P)^[n] f) ∧ (∀ s, 0 ≤ (op P)^[n] f s) ∧
    (∀ s, (op P)^[n] f s ≤ c*speed P^n*control P δ s) := by
  induction n with
  | zero => simpa only [Function.iterate_zero_apply,pow_zero,mul_one] using And.intro hf ⟨hn,hu⟩
  | succ n ih =>
    rw [Function.iterate_succ_apply']
    refine ⟨op_meas P ih.1, op_positive P ih.2.1, fun s => ?_⟩
    rw [pow_succ,← mul_assoc c]
    exact op_sub hδ hw (mul_nonneg hc (pow_nonneg (speed_pos P).le _)) ih.1 ih.2.1 ih.2.2 s

end ThreeSat.Path
