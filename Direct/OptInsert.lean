module
public import Direct.OptCubic
import all Direct.OptCubic
public import Direct.Insertion
import all Direct.Insertion
@[expose] public section


/-! Evaluate the cost of inserting one mixed warning without assuming
stationarity. The extra term contains one draw from the output law. -/
open MeasureTheory Set Filter Finset
open scoped NNReal Classical Topology
noncomputable section

namespace Random3SAT.Optimal

open ThreeSat.Upper (moments row response signMoment gapMoment)
open Random3SAT.Direct
open ThreeSat (Mean)


open ThreeSat.Tree (bounded' strengthGap)

variable {ν ξ : Survey} {c : ℝ}

def enlargedLaw (c : ℝ) (ν ξ : Survey) := (sides c ν).prod (warn ν ξ)

theorem mixed_hit (c : ℝ) (ν ξ : Survey) (k : ℕ) :
    Mean (enlargedLaw c ν ξ) (fun p => hit p ^ k)
      (moment ν k * moment ξ k * moment (update c ν) k) := by
  refine ((update_mean c ν k).prod (warn_moment ν ξ k)).congr ?_ (mul_comm _ _)
  intro p
  rw [hit,mul_pow]

theorem hit_cost (hc : 0 ≤ c) (hν : Integrable clauseLog (triples ν))
    (hξ : Integrable clauseLog (triples ξ)) :
    Mean (enlargedLaw c ν ξ) (fun p => -Real.log (1-hit p)) (cost3 ν ξ (update c ν)) := by
  refine Mean.series (fun j => (mixed_hit c ν ξ (j+1)).div (j+1:ℝ)) ?_ ?_
    (cost3_sum hν hξ (update_finite hc hν)).summable
  · intro j x
    exact div_nonneg (pow_nonneg (hit_range x).1 _) (by positivity)
  intro x
  apply Real.hasSum_pow_div_log_of_abs_lt_one
  rw [abs_of_nonneg (hit_range x).1]
  exact (hit_range x).2

theorem extended_cost (hc : 0 ≤ c) (hν : Integrable clauseLog (triples ν))
    (hξ : Integrable clauseLog (triples ξ)) :
    Mean (enlargedLaw c ν ξ) (fun p => -Real.log (1-enlarged p))
        (siteCost c ν + cost3 ν ξ (update c ν)) := by
  have H : Mean (sides c ν) (fun p => -siteLog p) (siteCost c ν) :=
    ⟨(site_of_clause hν c).1.neg,integral_neg _⟩
  refine ((H.fst (warn ν ξ)).add (hit_cost hc hν hξ)).congr ?_
  intro p
  rw [enlarged_eq,Real.log_mul (z_pos _).ne' (sub_pos.mpr (hit_range p).2).ne',siteLog]
  ring

theorem single_insert (hc : 0 ≤ c) (ν ξ : Survey) (k : ℕ) :
    Mean ((signs ν (rate c)).prod (warn ν ξ)) (single k) (insertAt c ν ξ 0 k) := by
  apply complement_mean (x:=fun p : Factor × Message => (p.1:ℝ) * (1-(p.2:ℝ)))
    (by fun_prop) (fun p => ⟨mul_nonneg p.1.2.1.le (sub_nonneg.mpr p.2.2.2.le),
      mul_le_one₀ p.1.2.2 (sub_nonneg.mpr p.2.2.2.le) (sub_le_self _ p.2.2.1)⟩) _ k
  intro j
  refine ((power_mean ν (rate c) j).prod (cross_mean ν ξ j)).congr ?_ ?_
  · intro p
    rw [mul_pow]
  simp only [rate_eq hc, self_cross,sub_zero,one_pow,mul_one,mul_sub]

theorem extended_mean (hc : 0 ≤ c) (ν ξ : Survey) (k : ℕ) :
    Mean (enlargedLaw c ν ξ) (fun p => enlarged p ^ k)
      (insertAt c ν ξ 0 k * field c ν k) := by
  have h := single_insert hc ν ξ k
  have h₁ : Mean (signs ν (rate c)) (fun b => ∫ w, single k (b,w) ∂warn ν ξ)
      (insertAt c ν ξ 0 k) :=
    ⟨h.integrable.integral_prod_left, (integral_prod _ h.integrable).symm.trans h.eq⟩
  have h₂ := h₁.prod (sign_mean hc ν k)
  have hi : Integrable (fun p => enlarged p ^ k) ((sides c ν).prod (warn ν ξ)) :=
    bounded' (by unfold enlarged; fun_prop) (b:=1) fun p =>
      ⟨pow_nonneg (enlarged_range p).1 _,pow_le_one₀ (enlarged_range p).1
        (enlarged_range p).2.le⟩
  refine ⟨hi,?_⟩
  rw [enlargedLaw,field,← h₂.eq,integral_prod _ hi]
  apply integral_congr_ae
  filter_upwards with p
  simp only [enlarged,mul_pow,integral_mul_const]
  rfl

theorem insert_sum (hc : 0 ≤ c) (hν : Integrable clauseLog (triples ν))
    (hξ : Integrable clauseLog (triples ξ)) :
    HasSum (fun j : ℕ => insertAt c ν ξ 0 (j+1) * field c ν (j+1) / (j+1:ℝ))
      (siteCost c ν + cost3 ν ξ (update c ν)) :=
  log_series (μ:=enlargedLaw c ν ξ) (f:=enlarged)
    (a:=fun k => insertAt c ν ξ 0 k * field c ν k)
    enlarged_range (extended_mean hc ν ξ) (extended_cost hc hν hξ)

end Random3SAT.Optimal
