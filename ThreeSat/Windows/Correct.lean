module
public import SatWindow
import all SatWindow
public import ThreeSat.Cascade.Matrix
import all ThreeSat.Cascade.Matrix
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


variable {E : Experiment} {J : Process} {P : PriorTable} {α : ℝ} {M : Densities}
    {A B : Chart} {t : Phase.Table} {b : Band} {X : Limit.Inputs}

theorem analyse_eq (t : Phase.Table) (A B : Chart) (b : Band) (F : Phase.Table) :
    analyse t left right A B b F =
      Slope.sheet A B left.size right.size b.r b.s
        (Slope.samples A B b.s t b.gas b.zone b.pol F) := by
  rfl

theorem correct [J.data.Bounds] (ha : Midpoint.Sound true A) (hb : Midpoint.Sound false B)
    (a : Limit.Data E J P) (hs : Tint.Accurate E.warning J.rate t)
    (hg : Canonical M) (hρ : (J.rate:ℝ) = 3*α/2) (hα : Info.Balanced J α)
    (hc : Window.check Limit.constants P t left right A B b X = true)
    (hi : Coordinate.H E.warning ∈ Icc b.low b.high) :
    E.difference J.rate α ≤ -54/10^9 := by
  simp only [Window.check,early,Bool.and_eq_true,decide_eq_true_eq,analyse_eq] at hc
  obtain ⟨⟨⟨⟨⟨h₁,h₂⟩,h₃⟩,h₄⟩,h₅⟩,h₆,h₇⟩ := hc
  have ht := Cascade.config h₁
  obtain ⟨hr,hu,_⟩ := of_decide_eq_true h₂
  have hβ := Cascade.bounded a.phase.rate
  have hw := a.good hi.1 X h₃
  have hh := a.gas h₄ hi.2
  have hx := Slope.sample_ok ha.valid hb.valid hr hu hs a.cal (hβ.trans Cascade.max_le)
    hh b.pol b.zone (shifts P left right (g Limit.constants P left right b X) b)
  have he := Cascade.matrix_bound ha.valid hb.valid hr hu ht hw h₇ hx.price hβ
  exact Value.ends a hg ha hb h₂ hρ hα
    (Value.sufficient ht a hw ha.valid hb.valid hr hu hi h₅ hx he h₆)

end ThreeSat.Window
