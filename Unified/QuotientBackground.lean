module
public import MeasurePort
public import Unified.QuotientTangent
import all Unified.QuotientTangent
@[expose] public section


/-! The two sign rows can be dependent. No bounded intensity, mass lower bound or
inverse-moment assumption is used in the one-request calculation. -/
noncomputable section
namespace Unified.Quotient
open Set Filter Topology MeasureTheory
open scoped unitInterval
open Stationarity Stationarity.Signs

/-- Entries are the two probabilities of at least one request, i.e. (1-A,1-B). -/
structure Background where
  μ : Measure Square
  prob : IsProbabilityMeasure μ
  safe : ∀ᵐ z ∂μ, (z.2 : ℝ) < 1
  finite : Integrable (fun z => L z.2) μ

attribute [instance] Background.prob

namespace Background
variable (b : Background)

theorem limits (z : Square) (hz : (z.2 : ℝ) < 1) :
    0 < Z z ∧ Z z ≤ 1 ∧ (u z : ℝ) ≤ z.2 := by
  have hp : 0 < Z z := sub_pos.mpr
    (lt_of_le_of_lt (mul_le_of_le_one_left z.2.2.1 z.1.2.2) hz)
  have he : Z z ≤ 1 := sub_le_self _ (mul_nonneg z.1.2.1 z.2.2.1)
  have hf : 1 - (z.1 : ℝ) ≤ Z z :=
    sub_le_sub_left (mul_le_of_le_one_right z.1.2.1 z.2.2.2) 1
  exact ⟨hp, he, (div_le_iff₀ hp).mpr
    ((mul_le_mul_of_nonneg_right hf z.2.2.1).trans_eq (mul_comm _ _))⟩

theorem site_integrable : Integrable (fun z => -Real.log (Z z)) b.μ := by
  apply b.finite.mono' (Z_m.log.neg.aestronglyMeasurable)
  refine b.safe.mono fun z hz => ?_
  obtain ⟨hp, he, _⟩ := limits z hz
  erw [Real.norm_of_nonneg (neg_nonneg.mpr (Real.log_nonpos hp.le he))]
  exact neg_le_neg (Real.log_le_log (sub_pos.mpr hz)
    (sub_le_sub_left (mul_le_of_le_one_left z.2.2.1 z.1.2.2) 1))

theorem output_integrable : Integrable L (b.μ.map u) := by
  have hm : Measurable L := ((measurable_const.sub measurable_subtype_coe).log).neg
  rw [integrable_map_measure hm.aestronglyMeasurable u_m.aemeasurable]
  apply b.finite.mono' (hm.comp u_m).aestronglyMeasurable
  refine b.safe.mono fun z hz => ?_
  have h := (limits z hz).2.2
  have h₁ := sub_pos.mpr (lt_of_le_of_lt h hz)
  change ‖-Real.log (1 - (u z : ℝ))‖ ≤ _
  rw [Real.norm_of_nonneg (neg_nonneg.mpr (Real.log_nonpos h₁.le
    (sub_le_self 1 (u z).2.1)))]
  exact neg_le_neg (Real.log_le_log (sub_pos.mpr hz) (sub_le_sub_left h 1))

def output : Literal :=
  ⟨b.μ.map u, Measure.isProbabilityMeasure_map u_m.aemeasurable, by
    rw [ae_map_iff u_m.aemeasurable (measurableSet_lt measurable_subtype_coe measurable_const)]
    exact b.safe.mono fun z hz => lt_of_le_of_lt (limits z hz).2.2 hz, b.output_integrable⟩

def mean : ℝ := ∫ z, -Real.log (Z z) ∂b.μ

def newZ (z : Square) (p : I) :=
  (1 - (z.1 : ℝ)) * (1 - (p : ℝ)) + (1 - (z.2 : ℝ)) -
  (1 - (z.1 : ℝ)) * (1 - (p : ℝ)) * (1 - (z.2 : ℝ))

def gain (w : Intensity) : ℝ :=
  ∫ zp, -Real.log (newZ zp.1 zp.2) + Real.log (Z zp.1) ∂b.μ.prod w.val

theorem gain_eq (w : Intensity) : b.gain w = inserted b.output w := by
  have hm : Measurable (fun z : I × I => L (pair z)) := by unfold L pair; fun_prop
  unfold gain inserted
  change _ = ∫ z, L (pair z) ∂(b.μ.map u).prod w.val
  have he : (b.μ.map u).prod w.val = (b.μ.prod w.val).map (Prod.map u id) := by
    simpa only [Measure.map_id] using
      Measure.map_prod_map b.μ w.val u_m (measurable_id (α := I))
  rw [he, integral_map (u_m.prodMap measurable_id).aemeasurable hm.aestronglyMeasurable]
  apply integral_congr_ae
  filter_upwards [Measure.quasiMeasurePreserving_fst.ae b.safe,
    Measure.quasiMeasurePreserving_snd.ae w.property.2.2.1] with zp hz hp
  have hz' := (limits zp.1 hz).1
  have hi : 0 < 1 - (u zp.1 : ℝ) * (zp.2 : ℝ) :=
    sub_pos.mpr (lt_of_le_of_lt (mul_le_of_le_one_left zp.2.2.1 (u zp.1).2.2) hp)
  change -Real.log (newZ zp.1 zp.2) + Real.log (Z zp.1) =
    -Real.log (1 - (u zp.1 : ℝ) * (zp.2 : ℝ))
  rw [newZ, AddClause.insert_normalizer, Real.log_mul hz'.ne' hi.ne']
  ring

/-- Exact first-sign expectation after padding by zeros to a rate of q/2. -/
def padded (q : ℝ) (w : Intensity) : ℝ :=
  (1 - 2/q * w.val.real univ) * b.mean +
    2/q * (∫ zp, -Real.log (newZ zp.1 zp.2) ∂b.μ.prod w.val)

theorem padded_eq (q : ℝ) (w : Intensity) :
    b.padded q w = b.mean + 2/q * inserted b.output w := by
  have hi : Integrable (fun zp : Square × I => -Real.log (Z zp.1)) (b.μ.prod w.val) := by
    simpa only [mul_one] using
      b.site_integrable.mul_prod (integrable_const (μ := w.val) (1 : ℝ))
  have hj : Integrable (fun zp : Square × I => L zp.2) (b.μ.prod w.val) := by
    simpa only [one_mul] using
      (integrable_const (μ := b.μ) (1 : ℝ)).mul_prod w.property.2.2.2
  have hn : Integrable (fun zp : Square × I => -Real.log (newZ zp.1 zp.2)) (b.μ.prod w.val) := by
    apply (hi.add hj).mono'
    · apply Measurable.aestronglyMeasurable
      unfold newZ
      fun_prop
    filter_upwards [Measure.quasiMeasurePreserving_fst.ae b.safe,
      Measure.quasiMeasurePreserving_snd.ae w.property.2.2.1] with zp hz hp
    obtain ⟨hz', hz1, _⟩ := limits zp.1 hz
    have hh := sub_le_sub_left (mul_le_of_le_one_left zp.2.2.1 (u zp.1).2.2) 1
    have ha := sub_pos.mpr hp
    have hb := lt_of_lt_of_le ha hh
    have hc := sub_le_self 1 (mul_nonneg (u zp.1).2.1 zp.2.2.1)
    rw [newZ, AddClause.insert_normalizer,
      Real.norm_of_nonneg (neg_nonneg.mpr (Real.log_nonpos (mul_nonneg hz'.le hb.le)
        (mul_le_one₀ hz1 hb.le hc))), Real.log_mul hz'.ne' hb.ne', neg_add]
    exact add_le_add (le_refl _) (neg_le_neg (Real.log_le_log ha hh))
  have hk : b.gain w =
      (∫ zp, -Real.log (newZ zp.1 zp.2) ∂b.μ.prod w.val) - w.val.real univ * b.mean := by
    have e := integral_sub hn hi
    rw [integral_fun_fst (fun a : Square => -Real.log (Z a)), smul_eq_mul] at e
    simpa only [sub_neg_eq_add] using! e
  rw [padded, ← b.gain_eq, hk]
  ring

end Background
open Stationarity.PoissonMix

/-- Sufficient inputs expressed using actual two-row laws. H and Y are computed
from these laws, including the conditional normalization of the output. -/
structure RowData (w v : Intensity) (l r : Background) where
  q : ℝ
  pos : 0 < q
  B : ℕ → ℕ → Background
  empty : (B 0 0).mean = 0
  old : ∀ i j, (B (i+1) j).mean = (B i j).padded q w
  fresh : ∀ i j, (B i (j+1)).mean = (B i j).padded q v
  kernel : Kernel (fun i j => (B i j).mean)
  left : l.mean = ∑' n, pmf q n * (B n 0).mean
  right : r.mean = ∑' n, pmf q n * (B 0 n).mean
  output : ∀ j, moments l.output.val j = ∑' n, pmf q n * moments (B n 0).output.val j

def RowData.toPair {w v : Intensity} {l r : Background} (D : RowData w v l r) :
    PairData w v l.output l.mean r.mean where
  q := D.q
  pos := D.pos
  H i j := (D.B i j).mean
  Y i j := (D.B i j).output
  empty := D.empty
  old i j := (D.old i j).trans ((D.B i j).padded_eq _ _)
  fresh i j := (D.fresh i j).trans ((D.B i j).padded_eq _ _)
  kernel := D.kernel
  left := D.left
  right := D.right
  output := D.output

def siteOfRows (B : Intensity → Background) (D : ∀ w v, RowData w v (B w) (B v)) : Site :=
  siteOfCounts (fun w => (B w).mean) (fun w => (B w).output) (fun w v => (D w v).toPair)

end Unified.Quotient
