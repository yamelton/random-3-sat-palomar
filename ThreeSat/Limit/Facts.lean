module
public import SatCap
import all SatCap
public import ThreeSat.Prior.Budget
import all ThreeSat.Prior.Budget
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


def constants : Coeff := ⟨Curvature.B,Curvature.R,Curvature.L⟩
def atH (h : ℤ) := lift h span
def atRate (k : ℤ) := lift k scale

theorem atH_eq (h : ℤ) : atH h = (h:ℝ)/10^8 := by norm_num [atH,lift,span]
theorem rate_eq (k : ℤ) : atRate k = (k:ℝ)/10^6 := by norm_num [atRate,lift,scale]
theorem loss_eq (h : ℤ) : atH (loss h) = funds (atH h) := by
  simp only [atH_eq,loss,Int.cast_sub,Int.cast_ofNat,funds]; ring

structure Data (E : Experiment) (U : Process) (P : PriorTable) : Prop where
  cal : E.Calibrated
  prior : E.prior = U.data.ν
  caps : Curvature.Prior E
  phase : Phase.Input E.warning.prior U.rate
  table : Correct E P
  paid : coarse P left right = true

variable {E : Experiment} {U : Process} {P : PriorTable} {h : ℤ}

theorem Data.loss (s : Data E U P) (hl : atH h ≤ Coordinate.H E.warning) :
    Curvature.shortfall E.warning ≤ funds (atH h) := by
  rw [Curvature.shortfall,funds]
  exact sub_le_sub (H_limit s.prior s.table s.paid) hl

theorem Data.upper (s : Data E U P) (hs : 4/10000 < Curvature.shortfall E.warning) :
    Coordinate.H E.warning ≤ atH 19868512 := by
  rw [Curvature.shortfall] at hs
  rw [atH_eq,Int.cast_ofNat]
  linarith only [H_limit s.prior s.table s.paid,hs]

theorem from_low {v : Box} {x : ℝ} (h : Holds v x) (he : 0 ≤ v.lo) : 0 ≤ x := by
  apply nonneg_of_mul_nonneg_left _ dpos
  exact (show (0:ℝ) ≤ v.lo by exact_mod_cast he).trans h.low

theorem lift_ok (a : ℤ) {b : ℤ} (hb : 0 < (b:ℝ)) :
    Holds (Box.rat a b) (lift a b) := rat a (by exact_mod_cast hb)

theorem atH_ok (a : ℤ) : Holds (Box.rat a span) (atH a) := rat a (by decide)
theorem rate_ok (a : ℤ) : Holds (Box.rat a scale) (atRate a) := rat a (by decide)

theorem gas_aux {t gas : ℤ} {r : ℝ} (hr : Holds Phase.rateBox r)
    (hg : gasCheck h t gas = true) :
    0 < atRate t ∧ r*(hiA (atRate t)*atH h + hiB (atRate t)*(2547/10^4))
      ≤ lift gas R * hiD (atRate t) := by
  let u := Box.rat t scale
  let z := atRate t
  have he : Holds u z := rate_ok t
  have ha : Holds ((u*u+u+1).pow 2) (hiA z) := by
    rw [hiA,sq z]
    exact (((he.mul he).add he).add Enclosure.one).pow 2
  have hb : Holds (u.pow 4 * (u.scale 2 + 1)) (hiB z) := by
    rw [hiB,mul_comm 2]
    simpa only [Int.cast_ofNat] using (he.pow 4).mul ((he.scale 2).add Enclosure.one)
  have hd : Holds (u.scale 2 * (u+1).pow 2 * (u*u + Box.int 2)) (hiD z) := by
    rw [hiD,mul_comm 2,sq z]
    simpa only [Int.cast_ofNat] using ((he.scale 2).mul ((he.add Enclosure.one).pow 2)).mul
      ((he.mul he).add (integer 2))
  have hm : Holds (Box.rat 2547 10000) (2547/10^4) := by
    norm_num
    simpa using rat 2547 (by decide : (0:ℤ)<10000)
  obtain ⟨ht,hh⟩ := of_decide_eq_true hg
  exact ⟨div_pos (by exact_mod_cast ht) (by norm_num [scale]),
    sub_nonneg.mp (from_low (((lift_ok gas Rpos).mul hd).sub
      (hr.mul ((ha.mul (atH_ok h)).add (hb.mul hm)))) hh)⟩

theorem Data.gas (s : Data E U P) {t gas : ℤ} (hg : gasCheck h t gas = true)
    (hh : Coordinate.H E.warning ≤ atH h) :
    2*(U.rate:ℝ)*Polarized.height E.warning ≤ lift gas R := by
  obtain ⟨ht,he⟩ := gas_aux s.phase.rate hg
  have hm := mass_limit s.prior s.table s.paid
  have hv := (height (E:=E.warning) (s.cal.power 1) ht.le).trans
    (add_le_add (mul_le_mul_of_nonneg_left hh (show 0 ≤ hiA (atRate t) from sq_nonneg _))
      (mul_le_mul_of_nonneg_left hm (show 0 ≤ hiB (atRate t) by unfold hiB; positivity)))
  apply le_of_mul_le_mul_right _ (show 0 < hiD (atRate t) by unfold hiD; positivity)
  rw [mul_assoc,mul_comm (Polarized.height _)]
  exact (mul_le_mul_of_nonneg_left hv (by positivity)).trans he

end ThreeSat.Limit
