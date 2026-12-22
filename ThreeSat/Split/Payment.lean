module
public import ThreeSat.Split.Finite
import all ThreeSat.Split.Finite
@[expose] public section


/-! A diagonal bound with only finitely many entries above a
constant threshold. The scale of a column includes its normalization. -/
open MeasureTheory Set Real Finset Filter ThreeSat.Stability ThreeSat.Info
open scoped ComplexConjugate NNReal Classical Topology
noncomputable section

namespace ThreeSat.Split

open ThreeSat.Tree ThreeSat.Thin ThreeSat.Extremum ThreeSat.Blind

open ThreeSat.Mellin

open ThreeSat.Binomial

structure Design where
  S : Finset Index
  u : Vector
  τ : ℝ
  pos : 0 < τ
  lt : τ < 1

namespace Design

variable (T : Design) {E D : Experiment} {r : ℝ≥0}

def scale (T : Design) (m : Index) := if m ∈ T.S then T.u m else 0
def levelD (T : Design) (m : Index) := T.τ + Info.weight m.1 * (T.scale m)^2
def input (T : Design) (d : Vector) (m : Index) :=
  Info.weight m.1 * T.scale m * d m / T.levelD m
def amps (T : Design) (y : Vector) (m : Index) := T.scale m*y m
def form (T : Design) (y : Vector) := poly T.S (T.amps y)

theorem level_pos (m : Index) : 0 < T.levelD m :=
  add_pos_of_pos_of_nonneg T.pos (mul_nonneg (Info.weight_pos _).le (sq_nonneg _))

def Covers (T : Design) (E D : Experiment) (r : ℝ≥0) : Prop :=
  ∀ m : Index, 2*(r:ℝ)*3*(E.c (m.1+2) m.2 + D.c (m.1+2) m.2)^2 ≤
    4*T.levelD m*(D.c (m.1+2) m.2 + 2*E.c (m.1+2) m.2)

theorem ident (d : Vector) (m : Index) :
    Info.weight m.1 * d m^2 - 2*(Info.weight m.1 * d m * T.amps (T.input d) m) +
      Info.weight m.1*T.amps (T.input d) m*T.amps (T.input d) m +
      T.τ*T.input d m^2 = T.τ*Info.weight m.1*d m^2/T.levelD m := by
  have hn := (T.level_pos m).ne'
  simp only [amps,input]
  field_simp
  rw [levelD]; ring

variable {T}

theorem Covers.cost (hc : T.Covers E D r) (hr : 0 < (r:ℝ)) (m : Index) :
    T.τ * Info.weight m.1 * Mellin.step E.warning D.warning m^2 / T.levelD m ≤
      (4*T.τ/(2*(r:ℝ))) * fare E D m := by
  have hh := mul_le_mul_of_nonneg_left (hc m)
    (mul_nonneg (mul_nonneg T.pos.le (Info.weight_pos m.1).le)
      (sq_nonneg (D.c (m.1+2) m.2-E.c (m.1+2) m.2)))
  rw [Mellin.step,Experiment.warning_c,Experiment.warning_c,fare,price]
  have hw := T.level_pos m
  field_simp
  linarith only [hh]

theorem Covers.bound (hc : T.Covers E D r) (hr : 0 < (r:ℝ))
    (h : E.Calibrated) (d : D.Calibrated) (hp : E.prior = D.prior) :
    ∃ y : Vector, ∃ c : ℝ, (∀ F : Frame, Mean F.law
      (fun z => 2*(diff E.warning D.warning z-T.form y z)^2) c) ∧
      c+T.τ*(∑ i ∈ T.S, y i^2) ≤ (4*T.τ/(2*(r:ℝ)))*totalCost E D := by
  let v := Mellin.step E.warning D.warning
  let y := T.input v
  have hw : E.warning.prior = D.warning.prior := by
    rw [Experiment.warning_prior,Experiment.warning_prior,hp]
  refine ⟨y,_,(fun F => residual F (E:=E.warning) (D:=D.warning) (h.power 1) (d.power 1)
    hw T.S (T.amps y)),entry_bound h d hp T.S (T.amps y) y ?_ ?_⟩
  · intro m _
    exact (T.ident v m).le.trans (hc.cost hr m)
  intro m hm
  have he := hc.cost hr m
  rw [levelD,scale,if_neg hm,zero_pow (by decide : 2≠0),mul_zero,add_zero,
    mul_assoc,mul_div_cancel_left₀ _ T.pos.ne'] at he
  exact he

end Design
end ThreeSat.Split

