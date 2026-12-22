module
public import TrackPower.Propose
import all TrackPower.Propose
@[expose] public section


/-! The proof associated to a front row verifies its two input
contractions, the slope calculation on all rear beams and the complete
array of dual sums. Its bound checks are part of the proof. -/
namespace TrackPower.Window
open ThreeSat Packet Radar Linear TrackBatch TrackMidpoint Cascade
set_option maxHeartbeats 1500000
set_option maxRecDepth 8192

abbrev Inlet := Radix.Data → Tape

def inputTape (c : Columns) : Inlet := fun x => Tape.make (source c x) 7 0 91

def tapeOK (z : Tape) (x : Radix.Data) :=
  Nat.beq z.bad 0 && Nat.beq z.word x.word && Nat.beq z.total x.total

theorem tapeOK_eq {z : Tape} {x : Radix.Data} (h : tapeOK z x = true) : MatchTape z x := by
  cases z
  simp only [tapeOK,Bool.and_eq_true,Nat.beq_eq] at h
  simp [MatchTape,h]

def Each (b : Band) (F : Phase.Table) (k : ℕ) (x : Bag) :=
  Bag.Valid rearData (value b F k) 0 b.s x ∧ x.bad = 0

def Prepared (b : Band) (F : Phase.Table) (base active : ℕ) (t : Inlet) (g : Evaluator) : Prop :=
  ∃ (c : Columns), BundleOK F c ∧ TablesOK b.gas base active ∧
    b.s ≤ rearData.size ∧ t = inputTape c ∧ Program 0 b.s g

theorem prepareBand (b : Band) (F : Phase.Table) (base active : ℕ) (t : Inlet)
    (g : Evaluator) (c : Columns)
    (hc : BundleOK F c) (ht : TablesOK b.gas base active) (hs : b.s ≤ rearData.size)
    (he : t = inputTape c) (hp : Program 0 b.s g) : Prepared b F base active t g :=
  ⟨c,hc,ht,hs,he,hp⟩

theorem verified (b : Band) (F : Phase.Table) (base active : ℕ) (t : Inlet)
    (g : Evaluator) (hb : Prepared b F base active t g)
    (k : ℕ) (p : PackedBeam) (a : Duet) (u : Mode) (x : Bag)
    (hp : Located k p) (hr : tapeOK (t p.re) a.1 = true) (hi : tapeOK (t p.im) a.2 = true)
    (hu : u = mode b base active p a) (hv : Gen.eqBag (g u) x = true)
    (hz : x.bad = 0) : Each b F k x := by
  obtain ⟨c,hc,ht,hs,rfl,hg⟩ := hb
  have ha : FeedOK c p a := ⟨tapeOK_eq hr,tapeOK_eq hi⟩
  have h : Frame b F k u := ⟨base,active,c,p,a,hu,ht,hc,hp.1,hp.2.1,hp.2.2,ha⟩
  exact ⟨calculated hg h rfl hs (Gen.eqBag_eq _ _ hv),hz⟩

end TrackPower.Window
