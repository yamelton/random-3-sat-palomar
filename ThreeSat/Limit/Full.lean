module
public import ThreeSat.Limit.Bend
import all ThreeSat.Limit.Bend
@[expose] public section

open Set Filter Finset Real Metric
open scoped Classical Topology
noncomputable section

namespace ThreeSat.Limit

open ThreeSat.Stencil ThreeSat.Enclosure ThreeSat.Packet ThreeSat.Linear
open scoped ComplexConjugate
set_option exponentiation.threshold 1024

open MeasureTheory ThreeSat.Info ThreeSat.Tree ThreeSat.Mellin ThreeSat.Thin ThreeSat.Coordinate
open scoped NNReal

open ThreeSat.Radar ThreeSat.Analytic ThreeSat.Spectrum ThreeSat.Weights

open ThreeSat.Stability ThreeSat.Hardy ThreeSat.Reference ThreeSat.Quadrature ThreeSat.Mesh

open ThreeSat.Blind ThreeSat.Tint

open ThreeSat.Prior


def center (G : Grid) (i j : ℕ) := lift (getAt G i j).x R
def bound (G : Grid) (i j : ℕ) := lift (getAt G i j).v R
def sizeD (G : Grid) (i j : ℕ) := lift (getAt G i j).d R

theorem upper_ok {x : ℝ} {a b h : ℤ} {n l : ℕ}
    (hu : x^2*D ≤ (side constants h n l:ℝ)) (hv : x^2*D ≤ (a:ℝ)) (hw : x^2*D ≤ (b:ℝ)) :
    x ≤ lift (upper constants h n l a b) R := by
  let z := min (side constants h n l) (min a b)
  have he : x^2*D ≤ (z:ℝ) := by
    rw [show z=_ from rfl,Int.cast_min,Int.cast_min]
    exact le_min hu (le_min hv hw)
  rw [lift,le_div_iff₀ Rpos]
  apply Prior.high_ok
  have hh := (floor_bounds (z*R^2) Enclosure.pos).2
  rw [Int.cast_mul,Int.cast_pow] at hh
  rw [mul_pow,Int.cast_add,Int.cast_one]
  apply le_of_mul_le_mul_right _ dpos
  rw [mul_right_comm]
  exact (mul_le_mul_of_nonneg_right he (sq_nonneg _)).trans hh

variable {E : Experiment} {U : Process} {P : PriorTable} {h : ℤ} {G : Grid} {i j : ℕ}

theorem Data.bound (s : Data E U P) (hl : atH h ≤ Coordinate.H E.warning) (X : Inputs)
    (hi : i < left.size) (hj : j < right.size) :
    C E i j ≤ Limit.bound (rows constants P left right h X) i j := by
  simp only [Limit.bound,getAt,rows,arr_lookup _ hi,arr_lookup _ hj]
  exact upper_ok (s.side hl i j) (s.base hl i j)
    ((mul_le_mul_of_nonneg_right (pow_le_pow_left₀ (E.c_range _ _).1 (C_upper s.cal hi j) 2)
      dpos.le).trans (s.table.prior hi hj).high)


structure Good (E : Experiment) (G : Grid) : Prop where
  upper : ∀ i < left.size, ∀ j < right.size, C E i j ≤ bound G i j
  test : fine left right G = true

theorem mark_ok {p : Marked} (h : proper p = true) :
    0 ≤ lift p.x R ∧ 0 < lift p.d R ∧ lift p.d R ≤ 68/100 ∧
      Curvature.cover 1 (lift p.d R ^ 2) (lift p.x R) (lift p.v R) := by
  obtain ⟨hx,hd,hu,he⟩ := of_decide_eq_true h
  have hw : 100*(p.d:ℝ) ≤ 68*R := by exact_mod_cast hu
  have hv : 3*((p.x:ℝ)+p.v)^2*R ≤ 4*(p.d:ℝ)^2*(p.x+2*p.v:ℝ) := by exact_mod_cast he
  refine ⟨div_nonneg (by exact_mod_cast hx) Rpos.le,div_pos (by exact_mod_cast hd) Rpos,
    (div_le_iff₀ Rpos).mpr (by linarith only [hw]),?_⟩
  have hr := Rpos
  unfold Curvature.cover lift
  field_simp
  linarith only [hv]

theorem Good.mark (h : Good E G) (hi : i < left.size) (hj : j < right.size) :
    proper (getAt G i j) = true := by
  have he := h.test
  simp only [fine,rangeAll,List.all_eq_true,List.mem_range] at he
  exact he i hi j hj

theorem Good.at (h : Good E G) (hi : i < left.size) (hj : j < right.size) :
    0 ≤ center G i j ∧ 0 < sizeD G i j ∧ sizeD G i j ≤ 68/100 ∧
      Curvature.cover 1 (sizeD G i j ^ 2) (center G i j) (C E i j) := by
  obtain ⟨hx,hd,hu,he⟩ := mark_ok (h.mark hi hj)
  exact ⟨hx,hd,hu,he.mono zero_le_one le_rfl le_rfl hx (E.c_range _ _).1 le_rfl
    (h.upper _ hi _ hj)⟩

theorem Data.good (s : Data E U P) (hl : atH h ≤ Coordinate.H E.warning) (X : Inputs)
    (ht : fine left right (rows constants P left right h X) = true) :
    Good E (rows constants P left right h X) :=
  ⟨fun _ hi _ hj => s.bound hl X hi hj,ht⟩

end ThreeSat.Limit
