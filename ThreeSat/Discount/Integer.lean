module
public import ThreeSat.Discount.Group
import all ThreeSat.Discount.Group
@[expose] public section


/-! Rounding the average upwards and the cubic minorant downwards. -/
open MeasureTheory Set Real Finset Filter ThreeSat.Stability ThreeSat.Info
open scoped ComplexConjugate NNReal Classical Topology
noncomputable section

namespace ThreeSat.Discount

open ThreeSat.Tree ThreeSat.Thin ThreeSat.Extremum ThreeSat.Mellin

open ThreeSat.Polarized

open ThreeSat.Coordinate ThreeSat.Analytic
open Complex (I)

open ThreeSat.Hardy ThreeSat.Reference ThreeSat.Quadrature Metric

open ThreeSat.Enclosure
set_option exponentiation.threshold 1024

open ThreeSat.Mesh ThreeSat.Blind


open ThreeSat.Curvature (design)

theorem blend_ok {x y : ℝ} {a b : ℤ} (ha : x ≤ real a) (hb : y ≤ real b) :
    (2*x+y)/3 ≤ real (blendUp a b) := by
  rw [real,le_div_iff₀ unit_pos] at ha hb ⊢
  have hh := (floor_bounds (2*a+b) (show (0:ℤ)<3 by decide)).2
  rw [Int.cast_add,Int.cast_mul,Int.cast_ofNat,Int.cast_ofNat] at hh
  rw [blendUp,Int.cast_add,Int.cast_one]
  linarith only [ha,hb,hh]

theorem ceil_mul (a b : ℤ) :
    real a*real b ≤ real (a*b/Discount.unit+1) := by
  have hh := (floor_bounds (a*b) (show 0<Discount.unit by decide)).2
  rw [Int.cast_mul] at hh
  rw [real,real,real,Int.cast_add,Int.cast_one,div_mul_div_comm]
  exact ((div_le_iff₀ unit_pos).mpr hh : (a:ℝ)*b/Discount.unit ≤ _)
    |> fun hw => by rw [← div_div]; exact div_le_div_of_nonneg_right hw unit_pos.le

theorem min_ok {x : ℝ} {a b : ℤ} (ha : x ≤ real a) (hb : x ≤ real b) :
    x ≤ real (min a b) := by
  simp only [real,le_div_iff₀ unit_pos,Int.cast_min] at *
  exact le_min ha hb

def raw (q : ℤ) :=
  let d := 1000*Discount.unit
  let v := 282*q
  (1000*(Discount.unit-q)*(d*d+d*v+v*v))/(718*d*d)

theorem raw_bound (q : ℤ) :
    real (raw q) ≤ Bands.minor design (real q) := by
  let d := 1000*Discount.unit
  let v := 282*q
  have hh := (floor_bounds (1000*(Discount.unit-q)*(d*d+d*v+v*v))
    (show 0 < 718*d*d by unfold d Discount.unit; norm_num)).1
  change (↑(raw q):ℝ)*↑(718*d*d:ℤ) ≤ _ at hh
  have he : design.τ = 282/1000 := rfl
  rw [Bands.minor,Split.Design.cap,he,real,real]
  unfold v d at hh
  push_cast at hh
  norm_num [Discount.unit] at hh ⊢
  linarith only [hh]

theorem reduce_ok {x : ℝ} {q : ℤ} (hx : x ∈ Set.Icc (0:ℝ) 1) (hq : x ≤ real q) :
    real (reduce q) ≤ Bands.minor design x := by
  have he := (raw_bound q).trans (Bands.minor_anti design hx.1 hq)
  change real (max 0 (raw q)) ≤ _
  rw [real,Int.cast_max,Int.cast_zero,div_le_iff₀ unit_pos]
  exact max_le (mul_nonneg (Bands.minor_nn _ hx) unit_pos.le) ((div_le_iff₀ unit_pos).mp he)

end ThreeSat.Discount

