module
public import TrackStair.Proof
import all TrackStair.Proof
@[expose] public section

namespace TrackStair
open ThreeSat Packet Radar Linear Cascade TrackPower TrackPower.Window TrackMidpoint TrackBatch TrackStability Finset
set_option maxHeartbeats 1500000
set_option maxRecDepth 8192
set_option exponentiation.threshold 1024
set_option Elab.async false


theorem verified (b : Band) (F : Phase.Table) (base active : ℕ) (t : Inlet) (g : Evaluator)
    (hb : Prepared b F base active t g) (f : Evaluator) (n : ℕ)
    (hn : Program 0 n f) (hw : Nat.ble n b.s = true)
    (k : ℕ) (p : PackedBeam) (a : Duet) (u : Mode) (q : ℕ) (x : Bag)
    (hp : Located k p) (hr : tapeOK (t p.re) a.1 = true) (hi : tapeOK (t p.im) a.2 = true)
    (hu : u = mode b base active p a) (hv : Gen.eqBag (f u) x = true)
    (hz : x.bad = 0) (hq : x.q = crop q n) : Each b F n q k x := by
  obtain ⟨c,hc,ht,hs,rfl,_⟩ := hb
  have ha : FeedOK c p a := ⟨tapeOK_eq hr,tapeOK_eq hi⟩
  have h : Frame b F k u := ⟨base,active,c,p,a,hu,ht,hc,hp.1,hp.2.1,hp.2.2,ha⟩
  have he := Nat.le_of_ble_eq_true hw
  rw [← Gen.eqBag_eq _ _ hv] at hz hq ⊢
  exact ⟨hn h (by simpa) hs,hz,he,hq⟩

theorem oneRow (b : Band) (F : Phase.Table) (m : Widths) (q : Words) (x : ℕ → Bag) (i : ℕ)
    (h : Each b F (m i) (q i) i (x i)) : Span b F m q x i 1 := by
  intro k hk hk'
  obtain rfl : k = i := by omega
  exact h

theorem moreRows (b : Band) (F : Phase.Table) (m : Widths) (q : Words)
    (x : ℕ → Bag) (i n p : ℕ)
    (ha : Span b F m q x i n) (hb : Span b F m q x (i+n) p) : Span b F m q x i (n+p) := by
  intro k hl hu
  by_cases hk : k < i+n
  · exact ha k hl hk
  · exact hb k (by omega) (by omega)

#print axioms verified
end TrackStair
