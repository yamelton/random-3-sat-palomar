module
public import ThreeSat.Value.Row
import all ThreeSat.Value.Row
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


def Combined (t : Term) (c h v z : ℝ) :=
  Holds t.cost c ∧ Holds t.height h ∧
  ∃ l w : ℝ, Holds t.linear l ∧ Holds (Prior.root t.squared) w ∧ v ≤ l+w*z

theorem aggregate {f : ℕ → ℕ → Term} {c h v z : Mat}
    (a : ∀ i < left.size, ∀ j < right.size, Covers (f i j) (c i j) (h i j) (v i j) (z i j)) :
    Combined (totals left right f) (Euclid.total left.size right.size c)
      (Euclid.total left.size right.size h) (Euclid.total left.size right.size v)
      (Euclid.radius left.size right.size z) := by
  unfold Combined totals
  dsimp only
  refine ⟨Prior.total_ok (N:=left) (M:=right) (f:=fun i j => (f i j).cost) (g:=c) (fun i hi j hj => (a i hi j hj).1),
    Prior.total_ok (N:=left) (M:=right) (f:=fun i j => (f i j).height) (g:=h) (fun i hi j hj => (a i hi j hj).2.1),?_⟩
  have he := fun i hi j hj => (a i hi j hj).2.2
  choose! l w hl hw hk using he
  refine ⟨Euclid.total left.size right.size l,Euclid.radius left.size right.size w,
    Prior.total_ok hl, Prior.root_ok (Euclid.rad _ _ _).pos ?_,(Euclid.mono hk).trans ?_⟩
  · rw [Euclid.rsq]
    exact Prior.total_ok hw
  rw [Euclid.add]
  exact add_le_add le_rfl (Slope.total_le (Euclid.rad _ _ _) (Euclid.rad _ _ _))

def height (E : Experiment) (G : Limit.Grid) :=
  budgetH (Limit.center G) (Packet.prior E)
def angleD (E : Experiment) (G : Limit.Grid) :=
  Euclid.dot left.size right.size F (u E G)
def pred (E : Experiment) (G : Limit.Grid) (b : Band) (L : Mat) :=
  Euclid.dot left.size right.size (direction (target E b) G) (u E G) +
    Euclid.dot left.size right.size L (u E G) + b.shift * angleD E G

theorem eq_pred (E : Experiment) (G : Limit.Grid) (b : Band) (L : Mat) :
    Euclid.total left.size right.size (first E G b L) = pred E G b L := by
  unfold first
  simp only [line,add_mul,mul_assoc,Euclid.add,Euclid.mul,pred,angleD,Euclid.dot]

theorem combined {E : Experiment} {G : Limit.Grid} {P : Prior.PriorTable}
    {L : Mat} {Y : Limit.Inputs}
    (h : E.Calibrated) (a : Prior.Correct E P)
    (w : Limit.Good E G) (v : Near Y L) (b : Band) :
    Combined (combine left right P G b Y)
      (valueCost (target E b) G) (height E G) (pred E G b L) (normD E G) := by
  rw [← eq_pred]
  exact aggregate fun i hi j hj => term_ok_at h a w v b hi hj

end ThreeSat.Value
