module
public import MeasurePort
public import ThreeSat.Tree.Marked
import all ThreeSat.Tree.Marked
public import ThreeSat.Stability.Flexible
import all ThreeSat.Stability.Flexible
@[expose] public section


/-!
The scalar fixed point and the exact recursive support law. The first
coordinate of every branch is the original survey. Its second coordinate
is the probability of being free and having a support of the given depth.
-/

open MeasureTheory Set ThreeSat.Stability
open scoped NNReal
noncomputable section

namespace ThreeSat.Tree

def strength (p : Msg × Msg) : Msg := ⟨p.1.val*p.2.val,
  mul_mem p.1.property (Ico_subset_Icc_self p.2.property)⟩

def strengthGap (p : Msg) : Factor :=
  ⟨1-p.val,sub_pos.mpr p.2.2,sub_le_self _ p.2.1⟩

def signOutput : Output Msg Factor := fun _ p =>
  ⟨∏ i, (1-(p i:ℝ)), Finset.prod_pos (fun i _ => sub_pos.mpr (p i).2.2),
    Finset.prod_le_one₀ (fun i _ => sub_nonneg.mpr (p i).2.2.le)
      (fun i _ => sub_le_self _ (p i).2.1)⟩

@[fun_prop] theorem strength_meas : Measurable strength := by unfold strength; fun_prop
@[fun_prop] theorem strengthGap_meas : Measurable strengthGap := by unfold strengthGap; fun_prop
@[fun_prop] theorem sign_meas (n : ℕ) : Measurable (signOutput n) := by
  unfold signOutput
  fun_prop

structure Process where
  data : Data
  rate : ℝ≥0
  upper : (rate:ℝ) ≤ 7
  stable : Flexible data rate
  field_mean : avg data.μ ≤ moment data.ν 1
  signs : mix rate ((data.ν.prod data.ν).map strength) signOutput = data.μ

def Process.ctrl (P : Process) : Witness P.data P.rate := Classical.choice P.stable.2

abbrev Child := {x : Msg × ℝ // 0 ≤ x.2 ∧ x.2 ≤ 1 - (x.1:ℝ)}
abbrev Siblings := Child × Child

def childX (x : Child) := x.val.1
def value (x : Child) : ℝ := x.val.1.val
def prob (x : Child) := x.val.2

@[fun_prop] theorem childX_meas : Measurable childX := by unfold childX; fun_prop
@[fun_prop] theorem value_meas : Measurable value := by unfold value; fun_prop
@[fun_prop] theorem prob_meas : Measurable prob := by unfold prob; fun_prop

theorem value_range (x : Child) : value x ∈ Ico (0:ℝ) 1 := x.val.1.property
theorem prob_nonneg (x : Child) : 0 ≤ prob x := x.property.1
theorem prob_le (x : Child) : prob x ≤ 1-value x := x.property.2
theorem prob_range (x : Child) : prob x ∈ Icc (0:ℝ) 1 :=
  ⟨prob_nonneg x, (prob_le x).trans (sub_le_self _ (value_range x).1)⟩

def pairStrength (z : Siblings) := strength (childX z.1,childX z.2)
def raw (z : Siblings) :=
  value z.1 * prob z.2 + value z.2 * prob z.1 + prob z.1 * prob z.2

theorem raw_nonneg (z : Siblings) : 0 ≤ raw z :=
  add_nonneg (add_nonneg (mul_nonneg (value_range _).1 (prob_nonneg _))
    (mul_nonneg (value_range _).1 (prob_nonneg _))) (mul_nonneg (prob_nonneg _) (prob_nonneg _))

theorem raw_le (z : Siblings) : raw z ≤ 1 - (pairStrength z:ℝ) := by
  have he (x : Child) : value x + prob x ∈ Icc (0:ℝ) 1 :=
    ⟨add_nonneg (value_range _).1 (prob_nonneg _), by linarith [prob_le x]⟩
  have hm := mul_le_one₀ (he z.1).2 (he z.2).1 (he z.2).2
  change raw z ≤ 1 - value z.1 * value z.2
  unfold raw
  linarith only [hm]

@[fun_prop] theorem pair_meas : Measurable pairStrength :=
  strength_meas.comp ((childX_meas.comp measurable_fst).prodMk (childX_meas.comp measurable_snd))

@[fun_prop] theorem raw_meas : Measurable raw := by unfold raw; fun_prop

def marks : Marks Siblings where
  gap x := strengthGap (pairStrength x)
  hit x := raw x / (1 - (pairStrength x:ℝ))
  mg := strengthGap_meas.comp pair_meas
  mh := by fun_prop
  range x := ⟨div_nonneg (raw_nonneg x) (sub_nonneg.mpr (pairStrength x).2.2.le),
    (div_le_one (sub_pos.mpr (pairStrength x).2.2)).mpr (raw_le x)⟩

theorem marks_intensity (x : Siblings) : marks.intensity x = raw x :=
  div_mul_cancel₀ _ (sub_pos.mpr (pairStrength x).2.2).ne'

structure Branch (P : Process) where
  law : Measure Child
  [probability : IsProbabilityMeasure law]
  survey : law.map childX = P.data.ν

attribute [instance] Branch.probability

def fieldFree (p : Pair) : ℝ := free (U p) (W p)
def seed (p : Pair) : Child :=
  ⟨(message p,fieldFree p), (legal p).free_pos.le,
    sub_le_self (1-U p) (legal p).right⟩

def node (z : Factor × Summary) : Child :=
  let p := (z.1,z.2.1)
  ⟨(message p,fieldFree p * (1-(z.2.2:ℝ))),
    mul_nonneg (legal p).free_pos.le (sub_nonneg.mpr z.2.2.2.2),
    (mul_le_of_le_one_right (legal p).free_pos.le (sub_le_self _ z.2.2.2.1)).trans
      (sub_le_self (1-U p) (legal p).right)⟩

@[fun_prop] theorem fieldFree_meas : Measurable fieldFree := by unfold fieldFree free; fun_prop
@[fun_prop] theorem seed_meas : Measurable seed := by unfold seed; apply Measurable.subtype_mk; fun_prop
@[fun_prop] theorem node_meas : Measurable node := by unfold node; apply Measurable.subtype_mk; fun_prop

def start (P : Process) : Branch P where
  law := P.data.law.map seed
  probability := Measure.isProbabilityMeasure_map seed_meas.aemeasurable
  survey := by rw [Measure.map_map childX_meas seed_meas]; exact P.data.fixed

namespace Branch
variable {P : Process} (L : Branch P)

abbrev pairLaw := L.law.prod L.law
abbrev batch := marks.law P.rate L.pairLaw

theorem pair_map : L.pairLaw.map pairStrength = (P.data.ν.prod P.data.ν).map strength := by
  rw [← L.survey, Measure.map_prod_map L.law L.law childX_meas childX_meas,
    Measure.map_map strength_meas (childX_meas.prodMap childX_meas)]
  rfl

theorem batch_fst : L.batch.map Prod.fst = P.data.μ := by
  rw [← P.signs,← L.pair_map,mix_input_map _ _ pair_meas sign_meas]
  unfold batch Marks.law
  rw [mix_map _ _ marks.pack_meas measurable_fst]
  rfl

abbrev star := P.data.μ.prod L.batch

theorem star_map : L.star.map (fun p => (p.1,p.2.1)) = P.data.law := by
  have h := Measure.map_prod_map P.data.μ L.batch measurable_id measurable_fst
  rw [Measure.map_id, L.batch_fst] at h
  exact h.symm

def step : Branch P where
  law := L.star.map node
  probability := Measure.isProbabilityMeasure_map node_meas.aemeasurable
  survey := by
    rw [Measure.map_map childX_meas node_meas]
    have h : P.data.law.map message = P.data.ν := P.data.fixed
    rw [← L.star_map, Measure.map_map message_measurable (by fun_prop)] at h
    exact h

end Branch

def layer (P : Process) : ℕ → Branch P
  | 0 => start P
  | n+1 => (layer P n).step

end ThreeSat.Tree
