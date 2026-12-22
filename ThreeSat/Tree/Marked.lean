module
public import ThreeSat.Tree.Marks
import all ThreeSat.Tree.Marks
public import ThreeSat.Tree.Distinguish
import all ThreeSat.Tree.Distinguish
public import ThreeSat.Stability.Distribution
import all ThreeSat.Stability.Distribution
@[expose] public section


/-!
The joint law of a product of warning gaps and the probability that none
of the corresponding sockets is marked. Inserting a point multiplies the
two coordinates by its gap and its probability of being unmarked.
-/

open MeasureTheory Set Finset ThreeSat.Stability
open scoped NNReal
noncomputable section

namespace ThreeSat.Tree

def combine (x y : Factor) : Factor :=
  ⟨x.val*y.val, mul_pos x.2.1 y.2.1, mul_le_one₀ x.2.2 y.2.1.le y.2.2⟩

@[fun_prop] theorem combine_meas : Measurable (fun z : Factor × Factor => combine z.1 z.2) := by
  apply Measurable.subtype_mk
  change Measurable (fun z : Factor × Factor => (z.1:ℝ)*(z.2:ℝ))
  fun_prop

abbrev Summary := Factor × Icc (0:ℝ) 1

variable {Ω : Type*} [MeasurableSpace Ω]

structure Marks (Ω : Type*) [MeasurableSpace Ω] where
  gap : Ω → Factor
  hit : Ω → ℝ
  mg : Measurable gap
  mh : Measurable hit
  range : ∀ x, hit x ∈ Icc (0:ℝ) 1

namespace Marks

variable (M : Marks Ω)

attribute [fun_prop] mg mh

def pack : Output Ω Summary := fun _ x =>
  (⟨∏ i, (M.gap (x i):ℝ),
    prod_pos (fun i _ => (M.gap (x i)).2.1),
    prod_le_one₀ (fun i _ => (M.gap (x i)).2.1.le) (fun i _ => (M.gap (x i)).2.2)⟩,
   ⟨∏ i, (1-M.hit (x i)),
    prod_nonneg (fun i _ => sub_nonneg.mpr (M.range (x i)).2),
    prod_le_one₀ (fun i _ => sub_nonneg.mpr (M.range (x i)).2)
      (fun i _ => sub_le_self _ (M.range (x i)).1)⟩)

@[fun_prop] theorem pack_meas (n : ℕ) : Measurable (M.pack n) := by
  unfold pack
  exact (Measurable.subtype_mk (by fun_prop)).prodMk (Measurable.subtype_mk (by fun_prop))

def law (r : ℝ≥0) (μ : Measure Ω) := mix r μ M.pack

instance law_prob (r : ℝ≥0) (μ : Measure Ω) [IsProbabilityMeasure μ] :
    IsProbabilityMeasure (M.law r μ) := mix_prob r μ M.pack_meas

def addOne (x : Ω) (z : Summary) := combine (M.gap x) z.1

theorem pack_remove {n : ℕ} (x : Fin (n+1) → Ω) (i : Fin (n+1)) :
    (M.pack (n+1) x).1 = M.addOne (x i) (M.pack n (fun j => x (i.succAbove j))) := by
  apply Subtype.ext
  exact i.prod_univ_succAbove (fun j => (M.gap (x j):ℝ))

def intensity (x : Ω) := M.hit x * (M.gap x:ℝ)

theorem intensity_range (x : Ω) : M.intensity x ∈ Icc (0:ℝ) 1 :=
  ⟨mul_nonneg (M.range x).1 (M.gap x).2.1.le,
    mul_le_one₀ (M.range x).2 (M.gap x).2.1.le (M.gap x).2.2⟩

def risk (W : Factor → ℝ) (z : Summary) := W z.1 * (1-(z.2:ℝ))
def price (W : Factor → ℝ) (p : Ω × Summary) := M.hit p.1 * W (M.addOne p.1 p.2)
def adj (W : Factor → ℝ) (p : Ω × Summary) :=
  M.price W p - M.intensity p.1 * risk W p.2 / 2

variable {W : Factor → ℝ} {C₀ : ℝ}

theorem risk_range (hw : ∀ z, W z ∈ Icc (0:ℝ) C₀) (z : Summary) :
    risk W z ∈ Icc (0:ℝ) C₀ :=
  ⟨mul_nonneg (hw _).1 (sub_nonneg.mpr z.2.2.2),
    (mul_le_of_le_one_right (hw _).1 (sub_le_self _ z.2.2.1)).trans (hw _).2⟩

theorem price_range (hw : ∀ z, W z ∈ Icc (0:ℝ) C₀) (p : Ω × Summary) :
    M.price W p ∈ Icc (0:ℝ) C₀ :=
  ⟨mul_nonneg (M.range _).1 (hw _).1,
    (mul_le_of_le_one_left (hw _).1 (M.range _).2).trans (hw _).2⟩

theorem adj_bound (hw : ∀ z, W z ∈ Icc (0:ℝ) C₀) (p : Ω × Summary) :
    |M.adj W p| ≤ C₀ := by
  have ha := M.price_range hw p
  have hb := risk_range hw p.2
  have hi := M.intensity_range p.1
  have h₀ := mul_nonneg hi.1 hb.1
  have h₁ := mul_le_of_le_one_left hb.1 hi.2
  rw [adj, abs_le]
  constructor <;> linarith [ha.1,ha.2,hb.2]

@[fun_prop] theorem meas_intensity : Measurable M.intensity := by unfold intensity; fun_prop

theorem meas_risk (hm : Measurable W) : Measurable (risk W) := by unfold risk; fun_prop

theorem meas_price (hm : Measurable W) : Measurable (M.price W) := by
  have ha : Measurable (fun p : Ω × Summary => M.addOne p.1 p.2) :=
    combine_meas.comp ((M.mg.comp measurable_fst).prodMk (measurable_fst.comp measurable_snd))
  exact (M.mh.comp measurable_fst).mul (hm.comp ha)

theorem meas_adj (hm : Measurable W) : Measurable (M.adj W) :=
  (M.meas_price hm).sub (((M.meas_intensity.comp measurable_fst).mul
    ((meas_risk hm).comp measurable_snd)).div_const _)

theorem deletion (hw : ∀ z, W z ∈ Icc (0:ℝ) C₀)
    (hadd : ∀ (x : Ω) z, (M.gap x:ℝ) * W z ≤ W (combine (M.gap x) z))
    (n : ℕ) (x : Fin (n+1) → Ω) :
    risk W (M.pack (n+1) x) ≤ ∑ i, M.adj W (x i,M.pack n (fun j => x (i.succAbove j))) := by
  have hp := mark_union (fun i => M.hit (x i)) (fun i => M.range _)
  have he := mul_le_mul_of_nonneg_left hp (hw (M.pack (n+1) x).1).1
  rw [Finset.mul_sum] at he
  refine he.trans (sum_le_sum ?_)
  intro i _
  rw [M.pack_remove x i]
  let z := M.pack n (fun j => x (i.succAbove j))
  change W (M.addOne (x i) z) * (M.hit (x i) * (1-(1-(z.2:ℝ))/2)) ≤
    M.hit (x i)*W (M.addOne (x i) z) - (M.hit (x i)*(M.gap (x i):ℝ))*(W z.1*(1-(z.2:ℝ)))/2
  have hx : (M.gap (x i):ℝ) * W z.1 ≤ W (M.addOne (x i) z) := hadd (x i) z.1
  linarith only [mul_le_mul_of_nonneg_right hx
    (mul_nonneg (M.range (x i)).1 (sub_nonneg.mpr z.2.2.2))]

theorem palm (r : ℝ≥0) (μ : Measure Ω) [IsProbabilityMeasure μ]
    (hm : Measurable W) (hw : ∀ z, W z ∈ Icc (0:ℝ) C₀)
    (hadd : ∀ (x : Ω) z, (M.gap x:ℝ) * W z ≤ W (combine (M.gap x) z)) :
    (1 + (r:ℝ)*(∫ x, M.intensity x ∂μ)/2) * (∫ z, risk W z ∂M.law r μ) ≤
      r * (∫ p, M.price W p ∂μ.prod (M.law r μ)) := by
  have he := poisson_delete μ r M.pack_meas (meas_risk hm) (M.meas_adj hm)
    (fun z => (abs_of_nonneg (risk_range hw z).1).le.trans (risk_range hw z).2)
    (M.adj_bound hw) (by intro x; simp [risk,pack]) (M.deletion hw hadd)
  have a := Mean.of_int (bounded' (μ := μ) M.meas_intensity M.intensity_range)
  have b := Mean.of_int (bounded' (μ := M.law r μ) (meas_risk hm) (risk_range hw))
  have c := Mean.of_int (bounded' (μ := μ.prod (M.law r μ)) (M.meas_price hm) (M.price_range hw))
  have hd : (∫ p, M.adj W p ∂μ.prod (M.law r μ)) =
      (∫ p, M.price W p ∂μ.prod (M.law r μ)) -
        (∫ x, M.intensity x ∂μ) * (∫ z, risk W z ∂M.law r μ) / 2 :=
    (c.sub ((a.prod b).div 2)).eq
  change (∫ z, risk W z ∂M.law r μ) ≤ r * (∫ p, M.adj W p ∂μ.prod (M.law r μ)) at he
  rw [hd] at he
  linarith only [he]

end Marks
end ThreeSat.Tree
