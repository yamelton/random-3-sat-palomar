module
public import ThreeSat.Value.Term
import all ThreeSat.Value.Term
@[expose] public section

open Set Filter Finset Real Metric
open scoped Classical Topology
noncomputable section

namespace ThreeSat.Value

open ThreeSat.Enclosure ThreeSat.Packet ThreeSat.Linear
open scoped ComplexConjugate
set_option exponentiation.threshold 1024

open MeasureTheory ThreeSat.Info ThreeSat.Tree ThreeSat.Mellin ThreeSat.Thin ThreeSat.Coordinate
open scoped NNReal

open ThreeSat.Radar ThreeSat.Analytic ThreeSat.Spectrum 

open ThreeSat.Mesh

open ThreeSat.Tint hiding Chart

open ThreeSat.Euclid (Cap)

open ThreeSat.Blind
open ThreeSat.Cascade (Band)


def target (E : Experiment) (b : Band) := anchor E b.pol

def line (E : Experiment) (G : Limit.Grid) (b : Band) (L : Mat) (i j : ℕ) :=
  direction (target E b) G i j + L i j + b.shift * F i j

def piece (E : Experiment) (G : Limit.Grid) (b : Band) (i j : ℕ) :=
  Packet.W i j * price (C (target E b) i j) (Limit.center G i j)
def ht (E : Experiment) (G : Limit.Grid) (i j : ℕ) :=
  T i j*F i j*(Packet.prior E j^2-Limit.center G i j^2)
def first (E : Experiment) (G : Limit.Grid) (b : Band) (L : Mat) (i j : ℕ) :=
  line E G b L i j*u E G i j

def Near (Y : Limit.Inputs) (L : Mat) :=
  ∀ i < left.size, ∀ j < right.size, |lift (Limit.atX Y i j) S-L i j| ≤ 3/10^9

variable {E : Experiment} {G : Limit.Grid} {P : Prior.PriorTable}
    {L : Mat} {Y : Limit.Inputs} {i j : ℕ}

theorem row_ok (h : E.Calibrated) (a : Prior.Correct E P)
    (w : Limit.Good E G) (v : Near Y L) (b : Band) (hi : i < left.size) (hj : j < right.size) :
    Covers (row left right P G b Y i j)
      (piece E G b i j) (ht E G i j) (first E G b L i j) (d E G i j) := by
  have he := (scale_ok left i).mul (scale_ok right j)
  have hc : Holds ((read left i).scale*(read right j).scale) (T i j) := he
  have hf := hc.mul ((amp_ok left i).mul (amp_ok right j))
  have hr := Prior.root_ok ((anchor E b.pol).c_range _ _).1 (a.anchor b.pol hi hj)
  rw [piece,← Prior.square_T]
  refine term_ok (x:=Limit.center G i j) (d:=Limit.sizeD G i j) (u:=Limit.bound G i j)
    (y:=line E G b L i j) (w:=u E G i j)
    (Limit.lift_ok _ Rpos) (Limit.lift_ok _ Rpos) (Limit.lift_ok _ Rpos)
    hc hf (a.anchor false hi hj) (a.prior hi hj) hr (v _ hi _ hj) rfl ?_ ?_ (unit_d w hi hj)
  · have hl := pow_le_pow_left₀ ((diag E).c_range _ _).1 (Prior.C_lower h hi j) 2
    rw [← sq]
    exact mul_le_mul_of_nonneg_left (sub_le_sub hl le_rfl) (Prior.T_pos hi hj).le
  have hu := pow_le_pow_left₀ (E.c_range _ _).1 (w.upper i hi j hj) 2
  simp only [← sq]
  exact mul_le_mul_of_nonneg_left (sub_le_sub hu le_rfl) (Prior.T_pos hi hj).le

theorem term_ok_at (h : E.Calibrated) (a : Prior.Correct E P)
    (w : Limit.Good E G) (v : Near Y L) (b : Band) (hi : i < left.size) (hj : j < right.size) :
    Covers (get (get (terms left right P G b Y) i) j)
      (piece E G b i j) (ht E G i j) (first E G b L i j) (d E G i j) := by
  rw [terms,arr_lookup _ hi,arr_lookup _ hj]
  exact row_ok h a w v b hi hj

end ThreeSat.Value

