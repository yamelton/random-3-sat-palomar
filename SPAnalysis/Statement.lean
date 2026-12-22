module
public import SPAnalysis.Selection
import all SPAnalysis.Selection
public import Mathlib.Analysis.Complex.ExponentialBounds
public import EndpointAudit.Inputs
import all EndpointAudit.Inputs
@[expose] public section


noncomputable section
open MeasureTheory Set Filter
open scoped BigOperators Topology

namespace SurveyPropagation

def leftDensity (k : ℕ) : ℝ := if k=3 then 420/100 else (2:ℝ)^k*Real.log 2-2
def rightDensity (k : ℕ) : ℝ := if k=3 then 428/100 else (2:ℝ)^k*Real.log 2
def domain (k : ℕ) := Icc (leftDensity k) (rightDensity k)
def printed (row : SPA.Trial) : ℝ × ℝ := ((row.left10:ℝ)/10^10,(row.right10:ℝ)/10^10)

def bracket (k : ℕ) : ℝ × ℝ :=
  match SPA.trials.find? (fun row => row.k == k) with
  | some row => printed row
  | none =>
    let t := (2:ℝ)^k*Real.log 2-(1+Real.log 2)/2
    let shift := (k:ℝ)^2*(1/2:ℝ)^k
    (t-(2/3)*shift, t-(1/10)*shift)

theorem bracket_printed (row : SPA.Trial) (h : row ∈ SPA.trials) : bracket row.k = printed row := by
  simp only [SPA.trials,List.mem_cons,List.not_mem_nil,or_false] at h
  rcases h with h|h|h|h|h|h|h|h <;> subst row <;> rfl

private theorem shift_bound {k : ℕ} (hk : 3 ≤ k) : (k:ℝ)^2*(1/2:ℝ)^k ≤ 9/8 := by
  induction k, hk using Nat.le_induction with
  | base => norm_num
  | succ k hk ih =>
    have h : (3:ℝ) ≤ k := by exact_mod_cast hk
    have inc : ((k:ℝ)+1)^2 ≤ 2*(k:ℝ)^2 := by nlinarith [sq_nonneg ((k:ℝ)-2)]
    have hprod := mul_le_mul_of_nonneg_right inc (show 0 ≤ (1/2:ℝ)^k by positivity)
    rw [Nat.cast_add_one,pow_succ (1/2:ℝ)]
    linarith only [hprod,ih]

theorem bracket_in_domain (k : ℕ) (hk : 2 < k) :
    leftDensity k < (bracket k).1 ∧ (bracket k).1 < (bracket k).2 ∧ (bracket k).2 < rightDensity k := by
  by_cases small : k ≤ 10
  · interval_cases k <;>
      first | rw [show bracket 3 = printed SPA.row3 from rfl]
            | rw [show bracket 4 = printed SPA.row4 from rfl]
            | rw [show bracket 5 = printed SPA.row5 from rfl]
            | rw [show bracket 6 = printed SPA.row6 from rfl]
            | rw [show bracket 7 = printed SPA.row7 from rfl]
            | rw [show bracket 8 = printed SPA.row8 from rfl]
            | rw [show bracket 9 = printed SPA.row9 from rfl]
            | rw [show bracket 10 = printed SPA.row10 from rfl]
    all_goals
      norm_num [leftDensity,rightDensity,SPA.row3,SPA.row4,SPA.row5,SPA.row6,
        SPA.row7,SPA.row8,SPA.row9,SPA.row10,printed] <;>
      constructor <;> linarith only [Real.log_two_lt_d9, Real.log_two_gt_d9]
  · have big : 10 < k := by omega
    have no : SPA.trials.find? (fun r => r.k == k) = none := by
      apply List.find?_eq_none.mpr
      intro r hr
      have rle : r.k ≤ 10 := by
        simp only [SPA.trials,List.mem_cons,List.not_mem_nil,or_false] at hr
        rcases hr with h|h|h|h|h|h|h|h <;> subst r <;> decide
      simp [show r.k ≠ k by omega]
    rw [bracket,no]
    simp only [leftDensity,rightDensity,if_neg (show k ≠ 3 by omega)]
    have pos : 0 < (k:ℝ)^2*(1/2:ℝ)^k := by
      have h : (0:ℝ)<k := by exact_mod_cast (by omega : 0<k)
      positivity
    have bound := shift_bound (k := k) (by omega)
    refine ⟨?_,?_,?_⟩ <;> linarith only [Real.log_two_lt_d9,Real.log_two_gt_d9,bound,pos]

/-- Real panel hypotheses still to be instantiated for the stated
classes from the full numerical certificate. -/
structure PanelData (k : ℕ) (hk : 2 < k) (t : ℝ) where
  carrier : Set Law
  compact : IsCompact carrier
  N : ℕ
  entry : ordinary k hk t.toNNReal N ∈ carrier
  invariant : MapsTo (update k hk t.toNNReal) carrier carrier
  q : ℝ
  q_nonneg : 0 ≤ q
  q_lt_one : q < 1
  w : ℕ → ℝ
  w_pos : ∀ n, 0 < w n
  summable : Summable w
  contraction : ∀ x ∈ carrier, ∀ y ∈ carrier,
    squaredDistance w (update k hk t.toNNReal x) (update k hk t.toNNReal y) ≤ q*squaredDistance w x y
  finite : ∀ x ∈ carrier, finiteInverse x
  mean_pos : ∀ x ∈ carrier, 0 < moment x 1

def isSelection (k : ℕ) (hk : 2 < k) (η : ℝ → Law) : Prop :=
  ∀ t ∈ domain k, Tendsto (ordinary k hk t.toNNReal) atTop (𝓝 (η t)) ∧
    update k hk t.toNNReal (η t) = η t ∧ finiteInverse (η t) ∧ 0 < moment (η t) 1

def WeakConvergenceAndUniqueZero : Prop :=
  ∀ k (hk : 2 < k), ∃ (η : ℝ → Law) (a : ℝ), isSelection k hk η ∧
    a ∈ Ioo (bracket k).1 (bracket k).2 ∧ selectedScore k hk η a=0 ∧
    ∀ t ∈ domain k, selectedScore k hk η t=0 → t=a

/-- Assembly with explicit remaining hypotheses. No root, limiting law,
or numerical sign of a slope is included among the panel hypotheses. -/
theorem convergence_and_zero_of_panels_and_score
    (panels : ∀ k (hk : 2 < k) t, t ∈ domain k → Nonempty (PanelData k hk t))
    (scores : ∀ k (hk : 2 < k) (η : ℝ → Law), isSelection k hk η →
      ContinuousOn (selectedScore k hk η) (domain k) ∧
      (∀ t ∈ Ioo (leftDensity k) (rightDensity k), HasDerivAt (selectedScore k hk η)
        (∫ r, logCost r ∂(productLaw k (by omega) (η t) : Measure Message)) t) ∧
      selectedScore k hk η (bracket k).1 < 0 ∧ 0 < selectedScore k hk η (bracket k).2) :
    WeakConvergenceAndUniqueZero := by
  classical
  intro k hk
  have pick (t : ℝ) (ht : t ∈ domain k) : ∃ x : Law,
      Tendsto (ordinary k hk t.toNNReal) atTop (𝓝 x) ∧
      update k hk t.toNNReal x=x ∧ finiteInverse x ∧ 0 < moment x 1 := by
    obtain ⟨p⟩ := panels k hk t ht
    obtain ⟨x,hx,hfix,hlim,_⟩ := selected_from_moment_contraction k hk t.toNNReal p.carrier
      p.compact p.N p.entry p.invariant p.q_nonneg p.q_lt_one p.w p.w_pos p.summable p.contraction
    exact ⟨x,hlim,hfix,p.finite x hx,p.mean_pos x hx⟩
  let η (t : ℝ) := if ht : t ∈ domain k then (pick t ht).choose else initial
  have sel : isSelection k hk η := by
    intro t ht
    simpa only [η,dif_pos ht] using (pick t ht).choose_spec
  obtain ⟨cont,der,left,right⟩ := scores k hk η sel
  obtain ⟨a,b,c⟩ := bracket_in_domain k hk
  obtain ⟨v,hv,hzero,unique⟩ := unique_zero_of_inverse_cap k hk η a.le b.le c.le cont der
    (fun t ht => (sel t ⟨ht.1.le,ht.2.le⟩).2.2.1) (fun t ht => (sel t ⟨ht.1.le,ht.2.le⟩).2.2.2) left right
  exact ⟨η,v,sel,hv,hzero,unique⟩

end SurveyPropagation
