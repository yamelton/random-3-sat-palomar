module
public import ThreeSat.Model.Undo
import all ThreeSat.Model.Undo
public import ThreeSat.Model.Forecast
import all ThreeSat.Model.Forecast
@[expose] public section


/-! Transfer posterior information from the observed insertion to
the distinguished socket and to the remaining sockets. -/
open Filter Finset ThreeSat.Discrete Real ThreeSat.Matching ThreeSat.Scale
open scoped Classical Topology
noncomputable section

namespace ThreeSat.Model

namespace Template
variable (T : Template)


def lawOf (W : Window T.C) (b : ℕ) (z : T.Record) := T.posterior W b (T.showAll z)
def oldAt (a : T.L.A) (z : T.Record) := T.showAll (T.old a z)
def tag (a : T.L.A) (i : ℕ) (y : T.L.Tuple a) := T.L.S.tag y i
def actualAt (W : Window T.C) (b : ℕ) (a : T.L.A) (i : ℕ) (z : T.Record) :=
  T.message W b (T.showAll z) (T.endSlot a i z)

def forecastAt (W : Window T.C) (b : ℕ) (a : T.L.A) (i : ℕ) (r : T.Reading a) :=
  (T.idealReading W b a r).map (fun w => T.tag a i w.1)
def remoteAt (W : Window T.C) (b : ℕ) (a : T.L.A) (p : T.Slot) (r : T.Reading a) :=
  (T.idealReading W b a r).map (fun w => T.colour p w.2)

variable {T} {W : Window T.C} {b : ℕ} {a : T.L.A} {z : T.Record}

structure Ordinary (T : Template) (W : Window T.C) (b : ℕ) : Prop where
  ok : ∀ z, 0 < (T.sample W b).atom z → T.slack z.1

theorem Runs.ordinary' {ε : ℝ} (h : T.Runs W ε) :
    ∀ᶠ b in atTop, T.Ordinary W b :=
  h.ordinary.mono fun _ ho => ⟨fun z hz => (ho z hz).2.1⟩

theorem same_end {x y : T.Record} (he : T.showAll x = T.showAll y) (a : T.L.A) :
    T.last a x.1 = T.last a y.1 := by
  have hc := (Prod.mk.inj (Prod.mk.inj he).1).1
  rw [last,last,Face.endRank,Face.endRank,hc]

theorem Ordinary.conditional (h : T.Ordinary W b) (hz : 0 < (T.sample W b).atom z)
    (ht : ¬T.touched a z) :
    T.givenReading W b a (T.readings a z) =
    (T.lawOf W b z).map (fun x => T.hiddenAt a (T.removeAt a x)) := by
  exact Law.post_repr (T.sample W b) (T.removeAt a) T.showAll (T.starView a)
    _ (T.hiddenAt a) hz (fun _ hx => same_reading (h.ok _ hx) (h.ok _ hz) ht)
      (fun _ _ => rfl)

theorem Ordinary.transfer (h : T.Ordinary W b) (hz : 0 < (T.sample W b).atom z)
    (ht : ¬T.touched a z) (p : T.Slot) (f : T.Secret a → T.P.I)
    (he : ∀ x, 0 < (T.sample W b).atom x → T.showAll x = T.showAll z →
      T.colour p x = f (T.hiddenAt a (T.removeAt a x))) :
    (T.message W b (T.showAll z) p).tv ((T.idealReading W b a (T.readings a z)).map f)
      ≤ T.readingError W b a (T.readings a z) := by
  have hh : T.message W b (T.showAll z) p = (T.givenReading W b a (T.readings a z)).map f := by
    rw [h.conditional hz ht,Law.map_map]
    apply Law.map_congr
    intro x hx
    obtain ⟨hv,he'⟩ := posterior_cases (hz.trans_le ((T.sample W b).atom_le_map T.showAll z)) hx
    exact he x hv he'
  rw [hh]
  exact Law.tv_map _ _ _

theorem Ordinary.forecast (h : T.Ordinary W b) (hz : 0 < (T.sample W b).atom z)
    (ht : ¬T.touched a z) (i : ℕ) :
    (T.actualAt W b a i z).tv (T.forecastAt W b a i (T.readings a z)) ≤
      T.readingError W b a (T.readings a z) := by
  apply h.transfer hz ht (T.endSlot a i z) (fun w => T.tag a i w.1)
  intro x hx he
  have hh := (T.picked_iff (a := a) (h.ok x hx) (sample_cases hx).2.2
    (T.picked a x.1 x.2.2)).mp rfl
  change T.L.S.tag (x.2.2.1.1 (T.last a z.1)) i = T.L.S.tag (T.picked a x.1 x.2.2).1 i
  rw [← same_end he a,hh.1]

theorem Ordinary.remote (h : T.Ordinary W b) (hz : 0 < (T.sample W b).atom z)
    (ht : ¬T.touched a z) (p : T.Slot) (hp : p.1 ≠ .inl (T.last a z.1)) :
    (T.message W b (T.showAll z) p).tv (T.remoteAt W b a p (T.readings a z))
      ≤ T.readingError W b a (T.readings a z) := by
  apply h.transfer hz ht p (fun w => T.colour p w.2)
  intro x _ he
  rw [← same_end he a] at hp
  exact (old_label p hp).symm


end Template
end ThreeSat.Model
