module
public import TrackPower.Values
import all TrackPower.Values
public import ThreeSat.Packet.Proposals
import all ThreeSat.Packet.Proposals
@[expose] public section


namespace TrackPower
open ThreeSat Packet Enclosure TrackStability

def base (b : Bool) (k : ℕ) :=
  if b then B.one.add (B.rat ⟨k,31⟩ 120) else B.rat ⟨k,31⟩ 240

theorem val_base (b : Bool) (k : ℕ) : (base b k).val = offset b k := by
  cases b <;> simp [base,offset,Z.val]

abbrev Rule := ℕ → ℕ → ℕ → Bool

def rule (a neg : Bool) (l : List Mark) (p n e : ℕ) :=
  let w := B.mk ⟨p,n⟩ e
  let v := results a neg l w
  Q.agrees (arg w) neg &&
    Nat.ble (v.1.size*10^13) ((if a then 4 else 2)*d) &&
    Nat.ble (v.2.size*10^12) (2*d)

def run (r : Rule) (b : Bool) (k : ℕ) :=
  let w := base b k
  r w.c.p w.c.n w.e

def spec (a : Bool) (N : Nodes) (b : Bool) (k : ℕ) :=
  let t := values a N (offset b k)
  decide (t.1.size*10^13 ≤ (if a then 4 else 2)*D ∧ t.2.size*10^12 ≤ 2*D)

theorem run_spec (a neg : Bool) (N : Nodes) (hv : valid N.toList = true)
    (b : Bool) (k : ℕ) (h : run (rule a neg N.toList) b k = true) :
    spec a N b k = true := by
  let w := base b k
  let t := results a neg N.toList w
  change (Q.agrees (arg w) neg && Nat.ble (t.1.size*10^13) ((if a then 4 else 2)*d) &&
      Nat.ble (t.2.size*10^12) (2*d)) = true at h
  simp only [Bool.and_eq_true,Nat.ble_eq] at h
  have E : (t.1.val,t.2.val) = values a N (offset b k) :=
    (val_results a neg N w hv h.1.1).trans (by rw [show w.val = _ from val_base b k])
  unfold spec
  rw [← E]
  apply decide_eq_true
  suffices t.1.val.size*10^13 ≤ (if a then 4 else 2)*D ∧ t.2.val.size*10^12 ≤ 2*D from this
  rw [← B.val_size,← B.val_size,← cast_d]
  constructor
  · have hh := Int.ofNat_le.mpr h.1.2
    simpa [apply_ite] using hh
  · have hh := Int.ofNat_le.mpr h.2
    simpa using hh

def Checked (p : ℕ → Bool) (a n : ℕ) : Prop := ∀ i, a ≤ i → i < a+n → p i = true

theorem sufficient (a : Bool) (N : Nodes) (hv : valid N.toList = true) (neg pos : Rule)
    (hn : neg = rule a true N.toList) (hp : pos = rule a false N.toList)
    (h₁ : Checked (run neg false) 0 31)
    (h₂ : Checked (run pos false) 31 273)
    (h₃ : Checked (run pos true) 0 (limit a*120+64)) :
    decide (pass a N = true) = true := by
  subst neg pos
  apply decide_eq_true
  change allX a (spec a N) = true
  simp only [allX,rangeAll,Bool.and_eq_true,List.all_eq_true,List.mem_range]
  constructor
  · intro k hk
    by_cases h : k < 31
    · exact run_spec a true N hv false k (h₁ k (by omega) h)
    · exact run_spec a false N hv false k (h₂ k (by omega) hk)
  · intro k hk
    exact run_spec a false N hv true k (h₃ k (by omega) (by omega))

end TrackPower

