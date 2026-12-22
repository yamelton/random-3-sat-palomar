module
public import ThreeSat.Prior.Moment
import all ThreeSat.Prior.Moment
public import ThreeSat.Prior.Check
import all ThreeSat.Prior.Check
public import ThreeSat.Curvature.Bounds
import all ThreeSat.Curvature.Bounds
@[expose] public section

open Set Filter Finset Real Metric
open scoped Classical Topology
noncomputable section

namespace ThreeSat.Prior

open ThreeSat.Stencil ThreeSat.Enclosure ThreeSat.Packet ThreeSat.Linear
open scoped ComplexConjugate
set_option exponentiation.threshold 1024

open MeasureTheory ThreeSat.Info ThreeSat.Tree ThreeSat.Mellin ThreeSat.Thin ThreeSat.Coordinate
open scoped NNReal

open ThreeSat.Radar ThreeSat.Analytic ThreeSat.Spectrum ThreeSat.Weights

open ThreeSat.Stability ThreeSat.Hardy ThreeSat.Reference ThreeSat.Quadrature ThreeSat.Mesh

open ThreeSat.Blind ThreeSat.Tint


theorem weight_ok (N : Nodes) (i : ℕ) :
    Holds (weight (read N i)) (coef N true i) := by
  simp only [coef,if_true,w,sq]
  exact ((scale_ok N i).mul (scale_ok N i)).mul (amp_ok N i)

theorem total_ok {N M : Nodes} {f : ℕ → ℕ → Box} {g : Mat}
    (h : ∀ i < N.size, ∀ j < M.size, Holds (f i j) (g i j)) :
    Holds (total N M f) (Euclid.total N.size M.size g) :=
  collect_ok fun i hi => collect_ok (h i hi)

variable {E : Experiment} {P : PriorTable} {U : Process}

theorem Correct.anchor (h : Correct E P) (pol : Bool) {i j : ℕ} (hi : i < left.size)
    (hj : j < right.size) :
    Holds (readAt P pol i j) (C (Tint.anchor E pol) i j ^ 2) := by
  rw [anchor_c _ _ hi]
  exact h _ _ hi _ hj

theorem Correct.prior (h : Correct E P) {i j : ℕ} (hi : i < left.size) (hj : j < right.size) :
    Holds (readAt P true i j) (Packet.prior E j ^ 2) := h _ _ hi _ hj

theorem Correct.mass (h : Correct E P) :
    Holds (Prior.mass P right) (approxMass (Packet.prior E)) :=
  collect_ok fun _ hj => (weight_ok _ _).mul (h.prior (shape_ok form_left).1 hj)

theorem coeff_eq (i j : ℕ) :
    T i j*F i j = coef left true i * coef right true j := by
  simp only [T,F,coef,w,if_true]; ring

theorem Correct.H (h : Correct E P) :
    Holds (Prior.H P left right) (budgetH (C (diag E)) (Packet.prior E)) := by
  unfold Prior.H total budgetH
  refine collect_ok fun i hi => collect_ok fun j hj => ?_
  rw [coeff_eq]
  exact ((weight_ok _ _).mul (weight_ok _ _)).mul
    ((h.prior hi hj).sub (h.anchor false hi hj))

theorem approx {v : Box} {x : ℝ} (h : Holds v x)
    {a b : ℤ} (hb : 0 < (b:ℝ)) (he : v.hi*b ≤ a*D) : x ≤ (a:ℝ)/b := by
  have hh : (v.hi:ℝ)*b ≤ (a:ℝ)*D := by exact_mod_cast he
  rw [le_div_iff₀ hb]
  apply le_of_mul_le_mul_right _ dpos
  rw [mul_right_comm]
  exact (mul_le_mul_of_nonneg_right h.high hb.le).trans hh

theorem mass_limit (hp : E.prior = U.data.ν) (h : Correct E P) (hc : coarse P left right = true) :
    Coordinate.mass E.warning ≤ 2547/10^4 := by
  have he := approx h.mass (by norm_num) (of_decide_eq_true hc).1
  push_cast at he
  linarith only [mass_cap hp,he]

theorem H_limit (hp : E.prior = U.data.ν) (h : Correct E P) (hc : coarse P left right = true) :
    Coordinate.H (diag E.warning) ≤ 19908512/10^8 := by
  have he := approx h.H (by norm_num) (of_decide_eq_true hc).2
  push_cast at he
  have hv := H_error (diag_cal E) ((diag_prior E).trans hp)
  rw [diag_warning,show Packet.prior (diag E) = Packet.prior E by
    funext j; rw [Packet.prior,Packet.prior,Experiment.b,Experiment.b,diag_prior]] at hv
  linarith only [(abs_le.mp hv).1,he]

theorem have_correct (h : Input E (singles atoms)) : Correct E initial := correct h

end ThreeSat.Prior
