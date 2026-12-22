module
public import ThreeSat.Model.Profiles
import all ThreeSat.Model.Profiles
@[expose] public section


/-! Labelled vertices, random permutations and the public observation. -/

open Filter Finset ThreeSat.Discrete Real ThreeSat.Matching ThreeSat.Scale
open scoped Classical Topology
noncomputable section

namespace ThreeSat.Model

namespace Template

variable (T : Template)

abbrev V := T.L.V ⊕ T.R.V
abbrev X := T.L.X ⊕ T.R.X
abbrev Mark := Marks T.L.V T.R.V T.L.X T.R.X
abbrev Wire := T.L.Port × T.R.Port
abbrev Graph := Wires T.L.V T.R.V
abbrev Config := World T.L.V T.R.V T.L.X T.R.X
abbrev Indices := Law (List T.V)
abbrev Raw := List T.V × T.Config
abbrev Record := T.Profile × T.Raw
abbrev Counts := Vec T.L.A × Vec T.R.A × Vec T.P.K
abbrev Public := T.Counts × List T.V × T.Graph × List T.X

def summary (x : T.Profile) : T.Counts :=
  (T.L.counts (T.n x),T.R.counts (T.k x),collect T.P.f (T.m x))

def s (x : T.Profile) := T.L.sockets (T.n x)
def t (x : T.Profile) := T.R.sockets (T.k x)
def vs (u : T.Counts) := T.L.S.slots Prod.fst (bank u.1)
def vt (u : T.Counts) := T.R.S.slots Prod.fst (bank u.2.1)

def marksLaw (x : T.Profile) : Law T.Mark :=
  marks T.L.S T.R.S Prod.fst Prod.fst (T.L.vertices (T.n x))
    (T.R.vertices (T.k x)) (T.n x) (T.k x)

def law (x : T.Profile) : Law T.Config :=
  planted T.L.S T.R.S Prod.fst Prod.fst (T.L.vertices (T.n x))
    (T.R.vertices (T.k x)) (T.n x) (T.k x) (T.m x)

def mark (v : T.V) (p : T.Mark) : T.X := Sum.elim (Sum.inl ∘ p.1) (Sum.inr ∘ p.2) v
def showPins (y : T.Raw) :=
  (y.1,y.2.2,Pin.read T.mark y.1 y.2.1)
def showAll (y : T.Record) : T.Public := (T.summary y.1,T.showPins y.2)
def hidden (I : T.Indices) (x : T.Profile) := I.prod (T.law x)
def record (I : T.Indices) (x : T.Profile) := (T.hidden I x).map (Prod.mk x)
def view (I : T.Indices) (x : T.Profile) := (T.record I x).map T.showAll

def code (x : T.Profile) :=
  Matching.code T.L.name T.R.name (T.s x) (T.t x) (collect T.P.f (T.m x))

def cost (I : T.Indices) (x : T.Profile) := T.code x - (T.view I x).H + I.H
def loss (x : T.Profile) := T.code x - (T.law x).entropy Prod.snd
def budget (I : T.Indices) := I.E (fun xs => (xs.length:ℝ)) * log (Fintype.card T.X)

theorem loss_eq (x : T.Profile) : T.loss x =
    deficit (T.marksLaw x) (firstTags T.L.S) (secondTags T.R.S)
      (T.s x) (T.t x) (T.m x) T.P.f T.L.name T.R.name := rfl

theorem view_H (I : T.Indices) (x : T.Profile) :
    (T.view I x).H = (seen I T.mark (T.law x)).H := by
  have he : seen I T.mark (T.law x) = (T.hidden I x).map T.showPins := by
    apply Law.ext
    intro f
    simp only [seen,Pin.display,hidden,Law.E_joint,Law.E_prod,Law.E_map,showPins,Pin.observe,Pin.read]
  rw [he,view,record,Law.map_map]
  change (T.hidden I x).entropy (fun z => (T.summary x,T.showPins z)) =
    (T.hidden I x).entropy T.showPins
  apply Law.entropy_congr
  simp

theorem cost_eq (I : T.Indices) (x : T.Profile) : T.cost I x =
    pinned I T.mark (T.marksLaw x) (firstTags T.L.S) (secondTags T.R.S)
      (T.s x) (T.t x) (T.m x) T.P.f T.L.name T.R.name := by
  rw [cost,view_H]
  rfl

theorem cost_bounds (I : T.Indices) (x : T.Profile) :
    T.loss x - T.budget I ≤ T.cost I x ∧ T.cost I x ≤ T.loss x := by
  rw [loss_eq,cost_eq]
  exact pin_bounds _ _

theorem visible (x : T.Profile) :
    Visible (T.marksLaw x) (firstTags T.L.S) (secondTags T.R.S)
      (T.s x) (T.t x) T.P.f T.L.name T.R.name := by
  intro z hz
  obtain ⟨hl,hr⟩ := (marks_pos (T.L.vertex_counts (T.n x)) (T.R.vertex_counts (T.k x)) z).mp hz
  exact ⟨T.L.agrees hl,T.R.agrees hr⟩

theorem loss_bounds {x : T.Profile} (hx : T.room x) :
    0 ≤ T.loss x ∧ T.loss x ≤ ((T.s x).card + ((T.t x).card:ℝ))*log (Fintype.card T.P.I) := by
  rw [loss_eq]
  exact ⟨deficit_nn (T.fits hx).feasible (T.visible x),
    deficit_upper (T.fits hx).feasible (T.visible x)⟩

theorem loss_KL {x : T.Profile} (hx : T.room x) :
    ((T.law x).map Prod.snd).KL (Law.draw (batch T.L.name T.R.name (T.s x) (T.t x)
      (collect T.P.f (T.m x)))) = T.loss x :=
  deficit_KL (T.fits hx).feasible (T.visible x)

structure Valid (x : T.Profile) (z : T.Config) : Prop where
  left : Placed Prod.fst T.L.S.classOf (T.L.vertices (T.n x)) (T.n x) z.1.1
  right : Placed Prod.fst T.R.S.classOf (T.R.vertices (T.k x)) (T.k x) z.1.2
  fills : Fills (T.L.S.colour z.1.1) (T.R.S.colour z.1.2) (T.s x) (T.t x) (T.m x) z.2

theorem support {x : T.Profile} (hx : T.room x) (z : T.Config) :
    0 < (T.law x).atom z ↔ T.Valid x z := by
  refine ((T.fits hx).support z).trans ?_
  exact ⟨fun h => ⟨h.1.1,h.1.2,h.2⟩,fun h => ⟨⟨h.left,h.right⟩,h.fills⟩⟩

variable {T} {x : T.Profile} {z : T.Config}

theorem Valid.publicFills (h : T.Valid x z) :
    Fills T.L.name T.R.name (T.s x) (T.t x) (collect T.P.f (T.m x)) z.2 :=
  agrees_on (h.fills.forget _) (T.L.agrees h.left) (T.R.agrees h.right)

theorem Valid.tags (h : T.Valid x z) :
    hist (T.L.S.colour z.1.1) (T.s x) = T.L.S.pools (T.n x) ∧
    hist (T.R.S.colour z.1.2) (T.t x) = T.R.S.pools (T.k x) :=
  ⟨T.L.S.palette _ h.left,T.R.S.palette _ h.right⟩

theorem Valid.visiblePools (h : T.Valid x z) :
    hist T.L.name (T.s x) = collect T.P.f (T.L.S.pools (T.n x)) ∧
    hist T.R.name (T.t x) = collect T.P.f (T.R.S.pools (T.k x)) := by
  rw [← h.tags.1,← h.tags.2,collect_hist,collect_hist]
  exact ⟨(hist_congr (T.L.agrees h.left)).symm,(hist_congr (T.R.agrees h.right)).symm⟩

end Template
end ThreeSat.Model
