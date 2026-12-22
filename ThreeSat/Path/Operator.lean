module
public import ThreeSat.Path.Cutoff
import all ThreeSat.Path.Cutoff
@[expose] public section


/-!
The path operator integrates against a fresh sibling message and a pair
of independent Poisson fields. It sums over the two signs and the two
choices of the distinguished clause slot with the Poisson intensity.
-/

open MeasureTheory Set ThreeSat.Stability ThreeSat.Tree
noncomputable section

namespace ThreeSat.Path

abbrev Test := Couple → ℝ
def terms (f : Test) (s : Couple) (z : Joint) := f (up z s) + f (down z s)
def op (P : Process) (f : Test) (s : Couple) := 2*(P.rate:ℝ)*(∫ z, terms f s z ∂P.data.joint)

theorem terms_meas {f : Test} (hf : Measurable f) :
    Measurable (fun z : Joint × Couple => terms f z.2 z.1) :=
  (hf.comp up_meas).add (hf.comp down_meas)

theorem terms_at {f : Test} (hf : Measurable f) (s : Couple) : Measurable (terms f s) :=
  ((terms_meas hf).comp measurable_swap).of_uncurry_left

theorem op_meas (P : Process) {f : Test} (hf : Measurable f) : Measurable (op P f) :=
  measurable_const.mul (terms_meas hf).stronglyMeasurable.integral_prod_left'.measurable

theorem terms_n {f : Test} (hn : ∀ s, 0 ≤ f s) (s : Couple) (z : Joint) : 0 ≤ terms f s z :=
  add_nonneg (hn _) (hn _)

variable (P : Process)

/-- A pointwise upper bound with an integrable majorant. The test itself
may be nonmeasurable, as occurs for a general weight. -/
def Bound (f g : Test) : Prop :=
  ∀ s, ∃ (k : Joint → ℝ) (a : ℝ), Mean P.data.joint k a ∧
    (∀ z, terms f s z ≤ k z) ∧ 2*(P.rate:ℝ)*a ≤ g s

theorem of_mean {f : Test} (hf : Measurable f) (hn : ∀ s, 0 ≤ f s) (s : Couple)
    {k : Joint → ℝ} {a b : ℝ} (hk : Mean P.data.joint k a)
    (hu : ∀ z, terms f s z ≤ k z) (hb : 2*(P.rate:ℝ)*a ≤ b) :
    Integrable (terms f s) P.data.joint ∧ op P f s ≤ b := by
  have hi := hk.integrable.mono' (terms_at hf s).aestronglyMeasurable
    (ae_of_all _ fun z => by
      rw [Real.norm_eq_abs,abs_of_nonneg (terms_n hn s z)]
      exact hu z)
  exact ⟨hi,le_trans (mul_le_mul_of_nonneg_left ((Mean.of_int hi).mono hk hu)
    (by positivity)) hb⟩

theorem rate_bound : 2*(P.rate:ℝ) ≤ 14 := by linarith only [P.upper]

theorem yieldI (x : Msg) :
    2*(P.rate:ℝ)*((∫ z, test P.ctrl.f x z ∂P.data.joint) / P.ctrl.f x) ≤ P.ctrl.speed := by
  rw [← mul_div_assoc,div_le_iff₀ (P.ctrl.positive x)]
  exact (P.ctrl.I x x.2).2

theorem op_cost : Bound P (cost P) (fun s => P.ctrl.speed*cost P s) := by
  intro s
  have hm (x : Msg) := (Mean.of_int (P.ctrl.I x x.2).1).div (P.ctrl.f x)
  refine ⟨_,_,((hm s.1).add (hm s.2)).scale (cost P s/2),(fun z => secant P z s),?_⟩
  have hi := add_le_add (yieldI P s.1) (yieldI P s.2)
  linarith only [mul_le_mul_of_nonneg_left hi (cn P s)]

def gapAvg := ∫ x, invGap x ∂P.data.ν
theorem gap_mean : Mean P.data.ν invGap (gapAvg P) := Mean.of_int P.data.finite
theorem gap_range : gapAvg P ∈ Icc (0:ℝ) (14/3) :=
  ⟨(gap_mean P).nonneg (fun x => (ip x).le), P.data.inv⟩

theorem bound70 : 2*(P.rate:ℝ)*gapAvg P ≤ 70 := by
  exact le_trans (mul_le_mul (rate_bound P) (gap_range P).2 (gap_range P).1 (by norm_num))
    (by norm_num)

theorem op_odds : Bound P odds (fun s => 140*cost P s) := by
  intro s
  refine ⟨_,_,((gap_mean P).fst P.data.law).scale (2*cost P s),?_,?_⟩
  · intro z
    unfold terms
    linarith only [odds_up z s,odds_down z s,slot_height P z.1 s]
  · linarith only [mul_le_mul_of_nonneg_left (bound70 P) (cn P s)]

def weakAvg (δ : ℝ) := ∫ p, small δ p ∂P.data.law

theorem op_radial {δ : ℝ} (hδ : 0 < δ) (hw : weakAvg P δ ≤ 3/40) :
    Bound P radial (fun s => q*radial s + 70*(3+δ⁻¹)*cost P s) := by
  intro s
  have hv : Mean P.data.ν (fun v => (v:ℝ)) P.meanX := by
    simpa only [pow_one] using! P.data.means_v 1
  have hb : Mean P.data.law (small δ) (weakAvg P δ) :=
    Mean.of_int (bounded' (small_meas _) (small_range _))
  refine ⟨_,_,((hv.prod hb).scale (2*radial s)).add
    (((gap_mean P).fst P.data.law).scale ((3+δ⁻¹)*cost P s)),(fun z => radial_both P hδ z s),?_⟩
  have hx := mul_le_mul P.meanX_bounds.2 hw (hb.nonneg fun x => (small_range _ x).1)
    (by norm_num)
  have hy : 2*(P.rate:ℝ)*(P.meanX*weakAvg P δ) ≤ (14:ℝ)*(430/1000*(3/40)) :=
    mul_le_mul (rate_bound P) hx ((hv.prod hb).nonneg
      (fun z => mul_nonneg z.1.2.1 (small_range _ _).1)) (by norm_num)
  have hc := mul_le_mul_of_nonneg_right (bound70 P)
    (mul_nonneg (show 0 ≤ 3+δ⁻¹ by positivity) (cn P s))
  unfold q
  linarith only [hc,mul_le_mul_of_nonneg_right hy (rn s),rn s]

end ThreeSat.Path
