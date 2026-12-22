module
public import ThreeSat.Roll.Forward
import all ThreeSat.Roll.Forward
public import ThreeSat.Limit.Full
import all ThreeSat.Limit.Full
@[expose] public section

open Set Filter Finset Real Metric
open scoped Classical Topology
noncomputable section

namespace ThreeSat.Roll

open ThreeSat.Stencil ThreeSat.Enclosure ThreeSat.Packet ThreeSat.Linear
open scoped ComplexConjugate
set_option exponentiation.threshold 1024

open MeasureTheory ThreeSat.Info ThreeSat.Tree ThreeSat.Mellin ThreeSat.Thin ThreeSat.Coordinate
open scoped NNReal

open ThreeSat.Radar ThreeSat.Analytic ThreeSat.Spectrum ThreeSat.Weights

open ThreeSat.Stability ThreeSat.Hardy ThreeSat.Reference ThreeSat.Quadrature ThreeSat.Mesh

open ThreeSat.Tint hiding Chart

open ThreeSat.Euclid (Cap)


variable {E : Experiment} {P : Prior.PriorTable} {J : Process} {i j : ℕ}

theorem per_entry {x : ℝ} {a : Box} (h : Holds a x) :
    |x - lift (a.mid*S/D) S| ≤ (error a:ℝ)/(D*S:ℤ) := by
  have he := lift_round (a.mid*S) dpos S_pos
  rw [show lift (a.mid*S) (D*S) = lift a.mid D by
    simp only [lift,Int.cast_mul,mul_div_mul_right _ _ S_pos.ne']] at he
  have hw : |x - lift a.mid D| ≤ (a.err:ℝ)/D := by
    rw [lift,← mul_div_cancel_right₀ x dpos.ne',← sub_div,abs_div,abs_of_pos dpos]
    exact div_le_div_of_nonneg_right h dpos.le
  rw [abs_sub_comm] at he
  refine (abs_sub_le _ _ _).trans ((add_le_add hw he).trans_eq ?_)
  rw [error,Int.cast_add,Int.cast_mul,Int.cast_mul]
  have hs := S_pos
  have hd := dpos
  field_simp

def task (E : Experiment) (r : ℝ≥0) (G : Limit.Grid) (pol : Bool) (i j : ℕ) :=
  2*(r:ℝ)*zw (Limit.center G) (C (anchor E pol)) i j

theorem shift_ok (s : Limit.Data E J P) (G : Limit.Grid) (pol : Bool)
    (hi : i < left.size) (hj : j < right.size) :
    Holds (Phase.cell (shiftArr left right P G pol) i j) (task E J.rate G pol i j) := by
  change Holds (get (get (shiftArr left right P G pol) i) j) _
  rw [shiftArr,arr_lookup _ hi,arr_lookup _ hj,task,zw,sq]
  have he := Limit.lift_ok (Limit.getAt G i j).x Rpos
  exact s.phase.rate.mul (((scale_ok left i).mul (scale_ok right j)).mul
    ((he.mul he).sub (s.table.anchor pol hi hj)))

theorem shift_cap (s : Limit.Data E J P) {G : Limit.Grid} {pol : Bool}
    (ht : shiftTest left right (shiftArr left right P G pol) = true) :
    Cap left.size right.size
      (fun i j => task E J.rate G pol i j - data (first (shiftArr left right P G pol)) i j)
        (3/10^7) := by
  let a := shiftArr left right P G pol
  let f (i j : ℕ) := error (Phase.cell a i j)
  have he : (10:ℝ)^14*(∑ i ∈ range left.size, ∑ j ∈ range right.size, (f i j:ℝ)^2) ≤
      9*((S:ℝ)*D)^2 := by
    simp only [shiftTest,decide_eq_true_eq,Radar.total_eq] at ht
    exact_mod_cast ht
  refine ⟨by norm_num, (Euclid.mono (y:=fun i j => ((f i j:ℝ)/(D*S:ℤ))^2)
    (fun i hi j hj => ?_)).trans ?_⟩
  · rw [← sq_abs]
    exact pow_le_pow_left₀ (abs_nonneg _) (per_entry (shift_ok s G pol hi hj)) 2
  simp only [Euclid.total,Int.cast_mul,div_pow,← sum_div]
  rw [div_le_iff₀ (pow_pos (mul_pos dpos S_pos) 2)]
  linarith only [he]

end ThreeSat.Roll
