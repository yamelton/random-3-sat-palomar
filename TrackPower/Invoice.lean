module
public import TrackPower.Trig
import all TrackPower.Trig
@[expose] public section


/-! Sufficient check for each original sample, including the actual
per-beam charge bound and every input guard of the packing argument. -/
namespace TrackPower.Signal
open ThreeSat Packet Radar Enclosure TrackMidpoint TrackBatch
set_option maxHeartbeats 1500000
set_option maxRecDepth 8192
set_option exponentiation.threshold 1024

abbrev Cost := Radix.Data → (ℕ → ℕ) → (ℕ → ℕ) → (ℕ → ℕ) → ℕ → ℕ

def amounts (a neg : Bool) (paint : Painter) (f : Rays) (g : Phases) (fee : Cost) (w : B) :=
  let v := render paint neg w
  let r := illum f w
  let z := rotate g w
  fee (pack v) (reals r) (re z) (im z) (word 0 (anchor a w))

def approve (a neg : Bool) (paint : Painter) (f : Rays) (g : Phases) (fee : Cost) (w : B) :=
  Q.agrees (arg w) neg && (render paint neg w).all legal &&
    Q.agrees (stem w) false && (illum f w).all rayFits &&
    (rotate g w).all phaseFits && sized 0 2 (anchor a w) &&
    Nat.ble (amounts a neg paint f g fee w) (Charge.allowance a)

structure Basis (a : Bool) (L : Nodes) (A : Chart) (fee : Cost) : Prop where
  hn : 0 < L.size
  hu : L.size ≤ 166
  hv : valid L.toList = true
  full : ∃ both rs xs, A = chart both rs ∧ Representation L.size A xs ∧
    ready L.size A = true ∧
    ∀ y h u v b, Charge.bound both (Charge.estimate L.size y h u v b) xs = fee y h u v b

theorem approved {a neg : Bool} {L : Nodes} {A : Chart} {fee : Cost}
    {paint : Painter} {f : Rays} {g : Phases} (basis : Basis a L A fee)
    (he : paint = signals a neg L.toList) (hf : f = rays a) (hg : g = phases)
    (w : B) (h : approve a neg paint f g fee w = true) :
    attempt a L A (prepare L.size A) w.val = true := by
  obtain ⟨hn,hu,hv,both,rs,xs,ha,hr,hd,hw⟩ := basis
  simp only [approve,Bool.and_eq_true,Nat.ble_eq] at h
  obtain ⟨⟨⟨⟨⟨⟨hx,hy⟩,hs⟩,huv⟩,hp⟩,hb⟩,hc⟩ := h
  have ht : Charge.Tables (expo a w.val) (phase w.val) (reals (illum f w))
      (re (rotate g w)) (im (rotate g w)) :=
    ⟨rays_real a f w hf hs huv,phases_real g w hg hp⟩
  have hz := positive hb
  rw [val_anchor] at hz
  have hu' := render_ok a neg L paint he hv w hx hy
  exact Charge.attempt_of hn hu ha hr hd hu'.1 ht hz hu'.2 (by rw [hw];exact hc)

def probe (a neg b : Bool) (p : Painter) (f : Rays) (g : Phases) (fee : Cost) (k : ℕ) :=
  approve a neg p f g fee (base b k)

theorem probes {a neg b : Bool} {L : Nodes} {A : Chart} {fee : Cost}
    {p : Painter} {f : Rays} {g : Phases} (basis : Basis a L A fee)
    (he : p = signals a neg L.toList) (hf : f = rays a) (hg : g = phases)
    {k : ℕ} (h : probe a neg b p f g fee k = true) :
    attempt a L A (prepare L.size A) (offset b k) = true := by
  rw [← val_base]
  exact approved basis he hf hg _ h

theorem sufficient (a : Bool) (L : Nodes) (A : Chart) (fee : Cost)
    (neg pos : Painter) (f : Rays) (g : Phases)
    (hb : Basis a L A fee)
    (hn : neg = signals a true L.toList) (hp : pos = signals a false L.toList)
    (hf : f = rays a) (hg : g = phases)
    (h₁ : Checked (probe a true false neg f g fee) 0 31)
    (h₂ : Checked (probe a false false pos f g fee) 31 273)
    (h₃ : Checked (probe a false true pos f g fee) 0 (limit a*120+64)) :
    decide (Radar.run a L A = true) = true := by
  apply decide_eq_true
  simp only [Radar.run,allX,rangeAll,Bool.and_eq_true,List.all_eq_true,List.mem_range]
  constructor
  · intro k hk
    by_cases h : k < 31
    · exact probes hb hn hf hg (h₁ k (by omega) h)
    · exact probes hb hp hf hg (h₂ k (by omega) hk)
  · intro k hk
    exact probes hb hp hf hg (h₃ k (by omega) (by omega))

end TrackPower.Signal

