module
public import ThreeSat.Windows.Correct
import all ThreeSat.Windows.Correct
public import ThreeSat.Windows.Verify
import all ThreeSat.Windows.Verify
public import ThreeSat.Tint.Paid
import all ThreeSat.Tint.Paid
@[expose] public section

open Set Filter Finset Real Metric
open scoped Classical Topology
noncomputable section

namespace ThreeSat.Window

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

open ThreeSat.Prior (PriorTable)


theorem prior_eq : Seed.initial = Prior.initial := by rfl
theorem constants_eq : Seed.constants = Limit.constants := by rfl

theorem cert_eq (b : Band) (X : Limit.Inputs) :
    cert b X = Window.check Limit.constants Prior.initial (levels shade)
      left right frontData rearData b X := by
  rw [cert,prior_eq,constants_eq]

structure Context (E : Experiment) (J : Process) (α : ℝ) : Prop where
  data : Limit.Data E J Prior.initial
  bounds : J.data.Bounds
  table : Tint.Accurate E.warning J.rate (levels shade)
  canonical : ∃ M : Densities, Canonical M
  rate : (J.rate:ℝ) = 3*α/2
  balanced : Info.Balanced J α

def Proved (l u : ℤ) :=
  ∀ {E : Experiment} {J : Process} {α : ℝ}, Context E J α →
    Coordinate.H E.warning ∈ Icc (Limit.atH l) (Limit.atH u) → E.difference J.rate α ≤ -54/10^9

theorem certified {b : Band} {X : Limit.Inputs} (hc : cert b X = true) :
    Proved b.h0 b.h1 := by
  intro E J α h hi
  letI : J.data.Bounds := h.bounds
  obtain ⟨M,hm⟩ := h.canonical
  rw [cert_eq] at hc
  exact correct Midpoint.front_sound Midpoint.rear_sound h.data h.table hm h.rate h.balanced hc hi

theorem join {l m u : ℤ} (h : Proved l m) (k : Proved m u) : Proved l u := by
  intro E J α a hi
  rcases le_total (Coordinate.H E.warning) (Limit.atH m) with he|he
  · exact h a ⟨hi.1,he⟩
  exact k a ⟨he,hi.2⟩

end ThreeSat.Window
