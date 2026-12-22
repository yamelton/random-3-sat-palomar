module
public import Direct.Site
import all Direct.Site
@[expose] public section


/-! At a fixed law the mean logarithmic cost of inserting one warning in a site equals the cost of a clause. -/
open Set Filter MeasureTheory ProbabilityTheory Finset
open scoped NNReal Classical Topology
noncomputable section

namespace Random3SAT.Direct

open ThreeSat ThreeSat.Tree
open ThreeSat.Upper (moments row row_pow integral_row response signMoment gapMoment)

theorem output_mean {r : ℝ} {ν : Survey}
    (hf : (sides r ν).map output = (ν : Measure Message)) (k : ℕ) :
    Mean (sides r ν) (fun p => (output p:ℝ)^k) (moment ν k) := by
  have hm : Measurable output := Stability.message_measurable
  constructor
  · exact bounded' (by fun_prop) (b:=1) fun p =>
      ⟨pow_nonneg (output p).2.1 _,pow_le_one₀ (output p).2.1 (output p).2.2.le⟩
  have he := (expectation ν k).eq
  rw [← hf,integral_map hm.aemeasurable (by fun_prop)] at he
  exact he

abbrev Extra := (Factor × Factor) × Message

def augmented (r : ℝ) (ν : Survey) := (sides r ν).prod (warnings ν)

def hit (p : Extra) := (output p.1:ℝ)*p.2

theorem hit_range (p : Extra) : hit p ∈ Ico (0:ℝ) 1 :=
  Stability.mul_mem (output _).2 (Ico_subset_Icc_self p.2.2)

theorem hit_mean {r : ℝ} {ν : Survey}
    (hf : (sides r ν).map output = (ν : Measure Message)) (k : ℕ) :
    Mean (augmented r ν) (fun p => hit p ^ k) (moment ν k ^ 3) := by
  refine ((output_mean hf k).prod (warning_moment ν k)).congr ?_ ?_
  · intro p
    rw [hit,mul_pow]
  ring

theorem hit_log {r : ℝ} {ν : Survey}
    (hf : (sides r ν).map output = (ν : Measure Message)) (hz : Zero r ν) :
    Mean (augmented r ν) (fun p => -Real.log (1-hit p)) (cost ν) := by
  have hs := clause_series ν hz.2.1
  rw [← hs.tsum_eq]
  refine Mean.series (fun j => (hit_mean hf (j+1)).div (j+1:ℝ)) ?_ ?_ hs.summable
  · intro j x
    exact div_nonneg (pow_nonneg (hit_range x).1 _) (by positivity)
  intro x
  apply Real.hasSum_pow_div_log_of_abs_lt_one
  rw [abs_of_nonneg (hit_range x).1]
  exact (hit_range x).2

def enlarged (p : Extra) : ℝ :=
  (1-(p.1.1:ℝ)*(1-(p.2:ℝ)))*(1-(p.1.2:ℝ))

theorem enlarged_eq (p : Extra) :
    1 - enlarged p = z p.1 * (1 - hit p) := by
  have h := (z_pos p.1).ne'
  unfold enlarged hit output
  dsimp only
  field_simp
  unfold z
  ring

theorem enlarged_range (p : Extra) : enlarged p ∈ Ico (0:ℝ) 1 := by
  constructor
  · exact mul_nonneg (sub_nonneg.mpr (mul_le_one₀ p.1.1.2.2
      (sub_nonneg.mpr p.2.2.2.le) (sub_le_self _ p.2.2.1))) (sub_nonneg.mpr p.1.2.2.2)
  apply sub_pos.mp
  rw [enlarged_eq]
  exact mul_pos (z_pos _) (sub_pos.mpr (hit_range p).2)

theorem enlarged_log {r : ℝ} {ν : Survey}
    (hf : (sides r ν).map output = (ν : Measure Message)) (hz : Zero r ν) :
    Mean (augmented r ν) (fun p => -Real.log (1-enlarged p))
        (2*r*cost ν + cost ν) := by
  refine (((site_mean hz).fst (warnings ν)).add (hit_log hf hz)).congr ?_
  intro p
  rw [enlarged_eq,Real.log_mul (z_pos _).ne' (sub_pos.mpr (hit_range p).2).ne',siteLog]
  ring

end Random3SAT.Direct

