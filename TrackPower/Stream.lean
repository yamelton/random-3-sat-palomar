module
public import TrackPower.Emit
import all TrackPower.Emit
public import TrackPower.Dense
import all TrackPower.Dense
@[expose] public section


/-! Compact the small value tables into single natural numbers before
applying the large transform. Every digit is proved to be exactly the
one requested by the corresponding frequency. -/
namespace TrackPower.Signal
open ThreeSat Packet Radar Enclosure TrackMidpoint TrackBatch
set_option maxHeartbeats 1500000
set_option maxRecDepth 8192
set_option exponentiation.threshold 1024

def bank (l : List ℕ) := Dense.digit 272 (Dense.word 272 l)

theorem bank_eq (xs : List ℕ) (h : ∀ x ∈ xs, x ≤ 32*d) :
    bank xs = fun i => xs.getD i 0 := by
  funext i
  induction xs generalizing i with
  | nil => simp [bank,Dense.digit_eq,Dense.word,List.getD]
  | cons x xs ih =>
    have ha := h x (List.mem_cons_self ..)
    have hx : x < 2^272 := lt_of_le_of_lt ha (by decide)
    cases i with
    | zero => exact Dense.first hx _
    | succ i =>
      have he := ih (fun y hy => h y (List.mem_cons_of_mem _ hy)) i
      simpa only [bank,Dense.word,Dense.rest hx,List.getD_eq_getElem?_getD,
        List.getElem?_cons_succ] using he

def bankH (u : List Q) := bank (u.map Q.m)
def bankR (u : List C) := bank (u.map fun v => word 2 v.re)
def bankI (u : List C) := bank (u.map fun v => word 2 v.im)

theorem hbank {u : List Q} (h : u.all rayFits = true) : bankH u = reals u := by
  apply bank_eq
  intro _ hv
  obtain ⟨x,hx,rfl⟩ := List.mem_map.mp hv
  exact Nat.ble_eq.mp (Bool.and_eq_true_iff.mp (List.all_eq_true.mp h _ hx)).1

theorem boundW {x : B} (h : sized 2 4 x = true) : word 2 x ≤ 32*d := by
  simp only [sized,Bool.and_eq_true,Nat.ble_eq] at h
  have := h.1.2
  omega

theorem pbank {u : List C} (h : u.all phaseFits = true) :
    bankR u = re u ∧ bankI u = im u := by
  simp only [List.all_eq_true,phaseFits,Bool.and_eq_true] at h
  constructor <;> apply bank_eq <;> intro _ hv <;>
    obtain ⟨x,hx,rfl⟩ := List.mem_map.mp hv
  · exact boundW (h x hx).1
  · exact boundW (h x hx).2

def streamAt (a neg : Bool) (p : Painter) (f : Rays) (g : Phases) (fee : Cost) (w : B) :=
  let v := render p neg w
  let h := illum f w
  let z := rotate g w
  Q.agrees (arg w) neg && v.all legal &&
    Q.agrees (stem w) false && h.all rayFits &&
    z.all phaseFits && sized 0 2 (anchor a w) &&
    Nat.ble (fee (pack v) (bankH h) (bankR z) (bankI z) (word 0 (anchor a w))) (Charge.allowance a)

def stream (a neg b : Bool) (p : Painter) (f : Rays) (g : Phases) (fee : Cost) (k : ℕ) :=
  streamAt a neg p f g fee (base b k)

theorem stream_eq (a neg b : Bool) (p : Painter) (f : Rays) (g : Phases) (fee : Cost) (k : ℕ) :
    stream a neg b p f g fee k = probe a neg b p f g fee k := by
  apply Bool.eq_iff_iff.mpr
  simp only [stream,streamAt,probe,approve,amounts,Bool.and_eq_true]
  constructor <;> intro h <;> refine ⟨h.1,?_⟩ <;>
    have h₁ := hbank h.1.1.1.2 <;> have h₂ := pbank h.1.1.2 <;>
    simpa only [h₁,h₂.1,h₂.2] using h.2

end TrackPower.Signal

