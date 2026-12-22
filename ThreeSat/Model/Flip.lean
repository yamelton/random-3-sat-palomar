module
public import ThreeSat.Model.Selection
import all ThreeSat.Model.Selection
public import ThreeSat.Matching.Exchange
import all ThreeSat.Matching.Exchange
@[expose] public section


open Filter Finset ThreeSat.Discrete Real ThreeSat.Matching ThreeSat.Scale
open scoped Classical Topology
noncomputable section
set_option backward.isDefEq.respectTransparency false

namespace ThreeSat.Model

namespace Template
variable (T : Template)


def reversePins (I : T.Indices) : T.flip.Indices := I.map (List.map Sum.swap)
def reverseConfig (z : T.Config) : T.flip.Config := (z.1.swap,exchange z.2)
def reverseRecord (z : T.Record) : T.flip.Record :=
  (z.1,z.2.1.map Sum.swap,T.reverseConfig z.2.2)
def reversePublic (z : T.Public) : T.flip.Public :=
  ((z.1.2.1,z.1.1,z.1.2.2),z.2.1.map Sum.swap,exchange z.2.2.1,z.2.2.2.map Sum.swap)

theorem restoreList {A B : Type} (x : List (A ⊕ B)) :
    (x.map Sum.swap).map Sum.swap = x := by
  induction x with
  | nil => rfl
  | cons i x ih => cases i <;> simp [ih]

theorem restorePublic (z : T.Public) : T.flip.reversePublic (T.reversePublic z) = z := by
  simp only [reversePublic,restoreList,reexchange]
  rfl

theorem reverse_H (I : T.Indices) : (T.reversePins I).H = I.H :=
  I.map_injective _ fun _ _ _ _ h => by
    simpa only [restoreList] using! congrArg (List.map Sum.swap) h

theorem flip_law {x : T.Profile} (hx : T.room x) :
    (T.law x).map T.reverseConfig = T.flip.law x := by
  let P := Law.draw (labels Prod.fst T.L.S.classOf (T.L.vertices (T.n x)) (T.n x))
  let Q := Law.draw (labels Prod.fst T.R.S.classOf (T.R.vertices (T.k x)) (T.k x))
  exact exchange_graph (P := P) (Q := Q) (a := T.L.S.colour) (b := T.R.S.colour)
    (s := T.s x) (t := T.t x) (m := T.m x) (T.fits hx).feasible

theorem flip_record {x : T.Profile} (hx : T.room x) (I : T.Indices) :
    (T.record I x).map T.reverseRecord = T.flip.record (T.reversePins I) x := by
  unfold record hidden; rw [← T.flip_law hx]
  apply Law.ext
  intro f
  simp only [Law.E_map,Law.E_prod,reverseRecord,reversePins]

theorem flip_show (z : T.Record) :
    T.flip.showAll (T.reverseRecord z) = T.reversePublic (T.showAll z) := by
  have he (v : T.V) (p : T.Mark) : T.flip.mark v.swap p.swap = (T.mark v p).swap := by
    cases v <;> rfl
  have hp (xs : List T.V) (p : T.Mark) :
      Pin.read T.flip.mark (xs.map Sum.swap) p.swap = (Pin.read T.mark xs p).map Sum.swap := by
    simp [Pin.read,List.map_map,Function.comp_def,he]
  simp only [showAll,reversePublic,reverseRecord,showPins,reverseConfig,hp]
  rfl

theorem flip_view {x : T.Profile} (hx : T.room x) (I : T.Indices) :
    T.flip.view (T.reversePins I) x = (T.view I x).map T.reversePublic := by
  unfold view; rw [← T.flip_record hx,Law.map_map,Law.map_map]
  exact Law.map_congr _ fun z _ => T.flip_show z

theorem flip_cost {x : T.Profile} (hx : T.room x) (I : T.Indices) :
    T.flip.cost (T.reversePins I) x = T.cost I x := by
  unfold cost; rw [T.flip_view hx,T.reverse_H]
  have hi : Function.Injective T.reversePublic := Function.LeftInverse.injective T.restorePublic
  rw [Law.map_injective _ _ (fun _ _ _ _ h => hi h)]
  have he : T.flip.code x = T.code x :=
    exchange_code T.L.name T.R.name (T.s x) (T.t x) (collect T.P.f (T.m x))
  rw [he]

theorem flip_H (I : T.Indices) (b : ℕ) :
    T.flip.H (T.reversePins I) b = T.H I b := by
  funext x
  have hb : T.flip.fitsBox b x = T.fitsBox b x := rfl
  unfold H; rw [hb,flip_room]
  by_cases hx : T.room x
  · rw [T.flip_cost hx I]
  · simp [hx]


end Template
end ThreeSat.Model
