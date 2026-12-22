module
public import ThreeSat.Batch.Series
import all ThreeSat.Batch.Series
@[expose] public section


/-! Interpretation of each group sum and of its one-time rounding. -/
open MeasureTheory Set Real Finset Filter ThreeSat.Stability ThreeSat.Info
open scoped ComplexConjugate NNReal Classical Topology
noncomputable section

namespace ThreeSat.Batch

open ThreeSat.Tree ThreeSat.Thin ThreeSat.Extremum ThreeSat.Mellin

open ThreeSat.Polarized

open ThreeSat.Coordinate ThreeSat.Analytic
open Complex (I)

open ThreeSat.Hardy ThreeSat.Reference ThreeSat.Quadrature Metric

open ThreeSat.Enclosure
set_option exponentiation.threshold 1024

open ThreeSat.Mesh ThreeSat.Blind

open ThreeSat.Discount ThreeSat.Weights ThreeSat.Enclosure


open ThreeSat.Spectrum (Densities)

def portion (A : Densities) (a b c : Bool) (m n : ℕ) (p : Pick) :=
  select b (basis a 20 p m)*(massAt A a 20 p * select c (basis a 20 p n))

def total (A : Densities) (a b c : Bool) (m n i : ℕ) :=
  ((block i).map (portion A a b c m n)).sum

variable {A : Densities} {a b c : Bool} {m n i : ℕ}

theorem component_ok (ha : Canonical A) (hm : m < orders a) (hn : n < orders a)
    {p : Pick} (hp : p ∈ block i) :
    Holds (component b c m n (term a p)) (portion A a b c m n p) := by
  have he := wt_ok ha (show 0<20 by decide)
    (show |Weights.Grid 20 p| ∈ Set.Icc (1/1000:ℝ) 1000 from
      ⟨(grid_bounds hp).1,(grid_bounds hp).2.trans (by norm_num)⟩) a
  rw [component,term_source _ _ hm,term_scale _ _ hn]
  exact (axis_ok (values_ok (by decide) _ _ _) _).mul
    (axis_scaled (values_ok (by decide) _ _ _) he _)

theorem subtotal (ha : Canonical A) (hm : m < orders a) (hn : n < orders a) (hi : i < G) :
    Holds (aggregate b c m n (Phase.lookup (chart a) i)) (total A a b c m n i) := by
  have hw (L : List Pick) (hl : ∀ p ∈ L, p ∈ block i)
      (x : Box) (y : ℝ) (hx : Holds x y) :
      Holds ((L.map (term a)).foldl (fun w t => w + component b c m n t) x)
        (y+(L.map (portion A a b c m n)).sum) := by
    induction L generalizing x y with
    | nil => simpa
    | cons p L ih =>
      rw [List.map_cons,List.foldl_cons,List.map_cons,List.sum_cons,← add_assoc]
      exact ih (fun q hq => hl q (List.mem_cons_of_mem _ hq)) _ _
        (hx.add (component_ok ha hm hn (hl p (List.mem_cons_self ..))))
  rw [chart,Phase.get _ hi]
  simpa only [zero_add] using! hw (block i) (fun _ hp => hp) _ _ Enclosure.zero

def value (x : ℤ) := (x:ℝ)/S
theorem s_pos : 0 < (S:ℝ) := by norm_num [S]

theorem center_error {z : Box} {x : ℝ} (h : Holds z x) (hi : fit z = true) :
    |x-value (center z)| ≤ 2/(S:ℝ) := by
  have he : (z.err:ℝ)*S ≤ D := by
    simp only [fit,decide_eq_true_eq] at hi
    exact_mod_cast hi
  have hh := mul_le_mul_of_nonneg_right h s_pos.le
  rw [← abs_of_pos s_pos,← abs_mul,abs_of_pos s_pos] at hh
  have hg := abs_le.mp (hh.trans he)
  have hw := floor_bounds (z.mid*S) Enclosure.pos
  rw [Int.cast_mul] at hw
  rw [value,center,sub_div' s_pos.ne',abs_div,abs_of_pos s_pos]
  apply div_le_div_of_nonneg_right _ s_pos.le
  rw [abs_le]
  constructor <;> apply le_of_mul_le_mul_right _ dpos <;>
    linarith only [hg.1,hg.2,hw.1,hw.2,dpos]

end ThreeSat.Batch
