module
public import Direct.OptMix
import all Direct.OptMix
@[expose] public section


/-! A one-sided Taylor estimate on each finite site moment. We pay
for removing any one old warning and retain the configurations with one
mixed warning. The estimate has a summable negative part. -/
open MeasureTheory Set Filter Finset
open scoped NNReal Classical Topology
noncomputable section

namespace Random3SAT.Optimal

open ThreeSat.Upper (moments row response signMoment gapMoment)
open Random3SAT.Direct
open ThreeSat (Mean)


open ThreeSat.Upper (row_mul)

def insertAt (c : ℝ) (ν ξ : Survey) (t : ℝ) (k : ℕ) :=
  row k (fun j => Real.exp (3*c/2*(1-t)^2 * cross ν ν j - 3*c/2) * cross ν ξ j)

def field (c : ℝ) (ν : Survey) (k : ℕ) := response c (moment ν) k

variable {c t : ℝ} (ν ξ : Survey)

theorem field_eq (c : ℝ) (k : ℕ) :
    field c ν k = row k (fun j => Real.exp (3*c/2 * cross ν ν j - 3*c/2)) := by
  unfold field response
  congr 1
  funext j
  simp only [self_cross,signMoment,mul_sub,mul_one]

theorem field_nonneg (hc : 0 ≤ c) (k : ℕ) : 0 ≤ field c ν k := by
  rw [field_eq]
  exact (((cross_preserves ν ν).scale (c:=3*c/2) (by positivity)).exp_shift _).nonneg _

theorem insert_nonneg (hc : 0 ≤ c) (t : ℝ) (k : ℕ) : 0 ≤ insertAt c ν ξ t k :=
  ((((cross_preserves ν ν).scale (c:=3*c/2*(1-t)^2) (by positivity)).exp_shift
    (3*c/2)).mul (cross_preserves ν ξ)).nonneg _

theorem insert_cont (c : ℝ) (k : ℕ) : Continuous (fun t => insertAt c ν ξ t k) := by
  unfold insertAt row
  fun_prop

theorem comparison (hc : 0 ≤ c) (ht : t ∈ Icc (0:ℝ) 1) (k : ℕ) :
    field c ν k - 3*c*t * insertAt c ν ν 0 k +
      3*c*t*(1-t) * insertAt c ν ξ t k ≤ field c (mix ν ξ ht) k := by
  let a := 3*c/2
  have ha : 0 ≤ a := by unfold a; positivity
  have ht' := sub_nonneg.mpr ht.2
  have ht₀ := ht.1
  let u := fun j => a*(1-t)^2 * cross ν ν j
  let d := fun j => a*(1-(1-t)^2) * cross ν ν j
  let v := fun j => 3*c*t*(1-t) * cross ν ξ j
  let w := fun j => a*t^2 * cross ξ ξ j
  have hu : Preserves u := (cross_preserves ν ν).scale (by positivity)
  have hd : Preserves d := (cross_preserves ν ν).scale
    (mul_nonneg ha (by nlinarith [mul_nonneg ht₀ ht']))
  have hv : Preserves v := (cross_preserves ν ξ).scale (by positivity)
  have hw : Preserves w := (cross_preserves ξ ξ).scale (by positivity)
  have first := loss_bound hu hd a k
  have next := step_bound hu hv hw a k
  have e (j : ℕ) : u j + d j = a * cross ν ν j := by unfold u d; ring
  have e' (j : ℕ) : u j + (v j + w j) = a * cross (mix ν ξ ht) (mix ν ξ ht) j := by
    rw [mix_cross]
    unfold u v w a
    ring
  simp_rw [e] at first
  simp_rw [e'] at next
  have he : row k (fun j => Real.exp (a * cross ν ν j - a) * d j) =
      a*(1-(1-t)^2) * insertAt c ν ν 0 k := by
    rw [insertAt,← row_mul]
    congr 1
    funext j
    simp only [d,a,sub_zero,one_pow,mul_one]
    ring
  rw [he] at first
  have he' : row k (fun j => Real.exp (u j - a) * v j) =
      3*c*t*(1-t) * insertAt c ν ξ t k := by
    rw [insertAt,← row_mul]
    congr 1
    funext j
    unfold u v a
    ring
  rw [he'] at next
  have hl : a*(1-(1-t)^2) ≤ 3*c*t := by
    unfold a
    nlinarith [mul_nonneg hc (sq_nonneg t)]
  rw [field_eq,field_eq]
  refine (add_le_add (le_trans ?_ first) le_rfl).trans next
  exact sub_le_sub_left (mul_le_mul_of_nonneg_right hl (insert_nonneg ν ν hc 0 k)) _

end Random3SAT.Optimal
