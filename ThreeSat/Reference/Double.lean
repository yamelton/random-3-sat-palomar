module
public import ThreeSat.Reference.Tests
import all ThreeSat.Reference.Tests
@[expose] public section


/-! Replacing two independent fields, one at a time. -/
open Set Filter Finset MeasureTheory Real
open scoped NNReal Classical Topology

namespace ThreeSat.Reference

open ThreeSat.Tree ThreeSat.Quadrature ThreeSat.Propagation


open ThreeSat.Stability
noncomputable section

def location (p : Point) : ℝ := (p.1:ℝ)/den
def Good (Q : Rule) : Prop := 0 < mass Q ∧
  ∀ p ∈ Q, (1/2^60:ℝ) ≤ location p ∧ location p ≤ 1 ∧ 0 ≤ p.2
def good (Q : Rule) := decide (0 < mass Q) &&
  Q.all fun p => decide (den ≤ p.1*2^60 ∧ p.1 ≤ den ∧ 0 ≤ p.2)
def twice (Q : Rule) (f : ℝ → ℝ → ℝ) :=
  average den Q (fun x => average den Q (f x))

variable {Q : Rule} {e : ℝ}

theorem good_sound (h : good Q) : Good Q := by
  simp only [good,Bool.and_eq_true,decide_eq_true_eq,List.all_eq_true] at h
  have hd : (0:ℝ) < den := by exact_mod_cast den_pos
  refine ⟨h.1,fun p hp => ?_⟩
  obtain ⟨a,b,c⟩ := h.2 p hp
  refine ⟨?_,(div_le_one hd).mpr (by exact_mod_cast b),c⟩
  rw [location,div_le_div_iff₀ (by norm_num) hd,one_mul]
  exact_mod_cast a

theorem Good.loc (h : Good Q) {p : Point} (hp : p ∈ Q) : location p ∈ Ioc (0:ℝ) 1 :=
  ⟨lt_of_lt_of_le (by norm_num) (h.2 p hp).1,(h.2 p hp).2.1⟩

theorem Good.control (h : Good Q) {p : Point} (hp : p ∈ Q) :
    Reference.control (location p) ≤ 65 := by
  have hh := log_le_log (by norm_num : (0:ℝ) < 1/2^60) (h.2 p hp).1
  rw [one_div,log_inv,log_pow] at hh
  unfold Reference.control
  norm_num at hh
  linarith only [hh,log_le_sub_one_of_pos (by norm_num : (0:ℝ)<2)]

theorem Good.variation (h : Good Q) : variation Q = mass Q := by
  unfold Quadrature.variation mass
  exact congrArg List.sum (List.map_congr_left (fun p hp => abs_of_nonneg (h.2 p hp).2.2))

theorem average_close {f g : ℝ → ℝ} (h : Good Q)
    (hc : ∀ p ∈ Q, |f (location p)-g (location p)| ≤ e) :
    |average den Q f-average den Q g| ≤ e := by
  have he (L : Rule) : eval den L f-eval den L g = eval den L (fun x => f x-g x) := by
    induction L with
    | nil => simp
    | cons p L ih => rw [eval_cons,eval_cons,eval_cons,add_sub_add_comm,ih,mul_sub]
  have hm : (0:ℝ) < mass Q := by exact_mod_cast h.1
  rw [Propagation.average,Propagation.average,← sub_div,he,abs_div,abs_of_pos hm,div_le_iff₀ hm,
    mul_comm e,← h.variation]
  exact eval_le Q hc

theorem average_mean {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω}
    {f : ℝ → Ω → ℝ} {a : ℝ → ℝ} (h : ∀ p ∈ Q, Mean μ (f (location p)) (a (location p))) :
    Mean μ (fun y => average den Q (fun x => f x y)) (average den Q a) := by
  apply Mean.div
  induction Q with
  | nil =>
    simp only [eval_nil]
    exact ⟨integrable_zero _ _ _,integral_zero _ _⟩
  | cons p L ih =>
    simp only [eval_cons]
    exact ((h p (List.mem_cons_self ..)).scale (p.2:ℝ)).add (ih
      (fun r hr => h r (List.mem_cons_of_mem _ hr)))

def Accurate (μ : Measure Factor) (Q : Rule) (e : ℝ) : Prop :=
  ∀ {g M}, Test g M → 0 < M →
    |(∫ x, g (x:ℝ) ∂μ)-average den Q g| ≤ e*M

variable {μ : Measure Factor} [IsProbabilityMeasure μ]

theorem double_error (h : Good Q) (hc : Accurate μ Q e) (he : 0 ≤ e)
    {f : ℝ → ℝ → ℝ} {b : ℝ → ℝ} {B C : ℝ}
    (hi : Integrable (fun z : Pair => f z.1 z.2) (μ.prod μ))
    (hl : ∀ y ∈ Ioc (0:ℝ) 1, Test (fun x => f x y) (b y))
    (hr : ∀ x ∈ Ioc (0:ℝ) 1, Test (f x) (b x))
    (hp : ∀ x ∈ Ioc (0:ℝ) 1, 0 < b x)
    (hb : Mean μ (fun x => b (x:ℝ)) B)
    (hk : ∀ p ∈ Q, b (location p) ≤ C) :
    |(∫ z : Pair, f z.1 z.2 ∂μ.prod μ) - twice Q f| ≤ e*B + e*C := by
  let G (x : ℝ) := ∫ y : Factor, f x y ∂μ
  have hg : Mean μ (fun y => average den Q (fun x => f x y)) (average den Q G) := by
    refine average_mean (f:=fun x (y : Factor) => f x y) (fun p hq => ?_)
    have ha := hr _ (h.loc hq)
    exact Mean.of_int (bounded ha.meas (fun y => ha.bound (Ioc_subset_Icc_self y.2)))
  have ha := Mean.of_int hi.integral_prod_right
  have hh := ha.sub hg
  rw [integral_prod_symm _ hi]
  refine (abs_sub_le _ (average den Q G) _).trans (add_le_add ?_ ?_)
  · rw [← hh.eq,← Real.norm_eq_abs]
    refine norm_integral_le_of_norm_le (hb.scale e).integrable
      (ae_of_all _ fun y => ?_) |>.trans (hb.scale e).eq.le
    rw [Real.norm_eq_abs]
    exact hc (hl _ y.2) (hp _ y.2)
  · refine average_close h (fun p hq => ?_)
    exact (hc (hr _ (h.loc hq)) (hp _ (h.loc hq))).trans
      (mul_le_mul_of_nonneg_left (hk p hq) he)

end
end ThreeSat.Reference

