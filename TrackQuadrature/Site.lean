module
public import TrackQuadrature.Packet
import all TrackQuadrature.Packet
@[expose] public section


/-! Exact transfer from packet certificates to the original site test. -/
namespace TrackQuadrature
open SPA
set_option maxHeartbeats 145000
set_option maxRecDepth 8192
set_option exponentiation.threshold 512

open SiteQuadrature

def columnsFor (ms : List M) (root : B) (start width : ℕ) :=
  (List.range' start width).map (prepColumn ms root)
def modesFor (ms : List M) (N : ℕ) := (List.range (N+1)).map (prepMode ms)
def run (keep : Bool) (p : Param) (modes : List Mode) (cols : List Column) :=
  modes.map fun m => collect keep p m cols
def joinRows (a b : List Packet) := a.zipWith Packet.join b

theorem columnsFor_append (ms : List M) (root : B) (start m n : ℕ) :
    columnsFor ms root start (m+n) =
    columnsFor ms root start m ++ columnsFor ms root (start+m) n := by
  unfold columnsFor
  rw [←List.range'_append,one_mul,List.map_append]

theorem run_append (keep : Bool) (p : Param) (modes : List Mode) (a b : List Column) :
    run keep p modes (a++b) = joinRows (run keep p modes a) (run keep p modes b) := by
  induction modes with
  | nil => rfl
  | cons m ms ih =>
    unfold run joinRows at *
    rw [List.map_cons,List.map_cons,List.map_cons,List.zipWith_cons_cons,collect_append,ih]

def Spectral (keep : Bool) (p : Param) (modes : List Mode) (ms : List M) (root : B)
    (start width : ℕ) (ps : List Packet) : Prop :=
  run keep p modes (columnsFor ms root start width) = ps

theorem Spectral.leaf {keep : Bool} {p : Param} {modes : List Mode} {ms : List M} {root : B}
    {start width : ℕ} {ps : List Packet} {cols : List Column}
    (hc : columnsFor ms root start width = cols) (hr : run keep p modes cols = ps) :
    Spectral keep p modes ms root start width ps := by
  unfold Spectral
  rw [hc,hr]

theorem Spectral.join {keep : Bool} {p : Param} {modes : List Mode} {ms : List M} {root : B}
    {start m n : ℕ} {a b : List Packet}
    (ha : Spectral keep p modes ms root start m a)
    (hb : Spectral keep p modes ms root (start+m) n b) :
    Spectral keep p modes ms root start (m+n) (joinRows a b) := by
  unfold Spectral at *
  rw [columnsFor_append,run_append,ha,hb]

structure Packet.R (a : Packet) (keep : Bool) (ms : Array Mark) (rate ey2 : I) (n : ℕ) : Prop where
  valid : (psis ms rate n).all ok = true
  site : A.R a.site (row ms rate ey2 n).1
  first : keep = true → B.R a.first (psis ms rate n)[0]!
  size : keep = true → a.ws.length = 1025
  wt : keep = true → ∀ j<1025,B.R a.ws[j]! (wtI (psis ms rate n)[j]! n j)

def validGrid (root : B) : Bool := (List.range 1025).all (gridOK root)

private theorem list_at {α β} [Inhabited α] [Inhabited β] (f : α → β) (xs : List α)
    (i : ℕ) (hi : i<xs.length) : (xs.map f)[i]! = f xs[i]! := by
  simp [getElem!_pos,hi]

private theorem summary_ok {ms : Array Mark} {r e : I} (xs : List Spot) (keep : Bool) (n : ℕ)
    (len : xs.length=1025) (good : ∀ j<1025,Spot.R xs[j]! r e (psis ms r n)[j]! n j) :
    Packet.R (packet keep xs) keep ms r e n := by
  constructor
  · apply Array.all_eq_true.mpr
    intro j hj
    rw [←getElem!_pos _ j hj]
    exact (good j (by rwa [psis_size] at hj)).psi.good
  · simp only [packet,row]
    apply sum_ok (by simp [len])
    intro j hj
    rw [list_at _ _ _ (by rwa [len])]
    exact (good j hj).site
  · intro hk
    have he : xs.headD default = xs[0]! := by cases xs <;> rfl
    simp only [packet,hk,if_true,he]
    exact (good 0 (by decide)).psi
  · intro hk
    simp [packet,hk,len]
  · intro hk j hj
    simp only [packet,hk,if_true]
    rw [list_at _ _ _ (by rwa [len])]
    exact (good j hj).wt

theorem packet_ok {p : Param} {r e : I} (hp : Param.R p r e) {l : List M} {ms : Array Mark}
    (hm : List.Forall₂ M.R l ms.toList) {root : B}
    (hr : B.R root (expNeg (neg (overNat pi 16)))) (hg : validGrid root = true)
    (keep : Bool) (n : ℕ) {a : Packet}
    (ha : collect keep p (prepMode l n) (columnsFor l root 0 1025) = a)
    (hv : a.valid = true) : Packet.R a keep ms r e n := by
  let xs := (columnsFor l root 0 1025).map (spot p (prepMode l n))
  have len : xs.length = 1025 := by simp [xs,columnsFor]
  have entry (j : ℕ) (hj : j<1025) :
      xs[j]! = spot p (prepMode l n) (prepColumn l root j) := by
    unfold xs columnsFor
    rw [list_at _ _ _ (by simp [hj]),list_at _ _ _ (by simp [hj])]
    rw [getElem!_pos _ j (by simp [hj]),List.getElem_range',one_mul,zero_add]
  change packet keep xs = a at ha
  subst a
  have good (j : ℕ) (hj : j<1025) : Spot.R xs[j]! r e (psis ms r n)[j]! n j := by
    have lt : j < xs.length := by rwa [len]
    have w : xs[j]!.valid = true := by
      rw [getElem!_pos xs j lt]
      exact List.all_eq_true.mp hv _ (List.getElem_mem lt)
    rw [entry j hj] at w ⊢
    exact spot_ok hp hm hr n j hj (List.all_eq_true.mp hg j (List.mem_range.mpr hj)) w
  exact summary_ok xs keep n len good

structure Data where
  k : ℕ
  t : B
  pi : B
  two : A
  root : B
  hdr : Header
  deriving Inhabited, Repr, DecidableEq

def rateI (r : Trial) (t : I) := overNat (scale t r.k) 2
def marksI (r : Trial) := makeMarks (warns r)
def ey2I (r : Trial) := expectation (warns r) fun x => powI (logCost x) 2

namespace Data
def rate (d : Data) := (d.t.stretch d.k).over 2
def param (d : Data) : Param := ⟨d.pi,d.rate,d.hdr.ey2⟩
def site (d : Data) (ps : List Packet) : A :=
  let v := (A.fromB (d.rate.times d.hdr.ey)).minus d.two
  let c := A.fromB ((d.t.stretch (d.k-1)).times d.hdr.clause)
  (v.minus c).plus (A.total (ps.map (·.site)))

def field (d : Data) := d.rate.times d.hdr.field
def fieldTest (d : Data) := Nat.ble d.field.h (B.r 8 5).l

structure R (d : Data) (r : Trial) (t : I) : Prop where
  k : d.k = r.k
  density : B.R d.t t
  pi : B.R d.pi SPA.pi
  pos : 0 < d.pi.l
  two : A.R d.two ln2
  root : B.R d.root (expNeg (neg (overNat SPA.pi 16)))
  grid : validGrid d.root = true
  hdr : Header.R d.hdr r

def Table (d : Data) (keep : Bool) (N : ℕ) (ps : List Packet) :=
  Spectral keep d.param (modesFor d.hdr.ms N) d.hdr.ms d.root 0 1025 ps

namespace R
variable {d : Data} {r : Trial} {t : I} {keep : Bool} {N : ℕ} {ps : List Packet}
theorem rate (h : R d r t) : B.R d.rate (rateI r t) := by
  unfold Data.rate
  rw [h.k]
  exact (h.density.stretch _).over (by decide)

theorem field (h : R d r t) (hf : d.fieldTest = true) :
    atMost (fieldCap (warns r) (rateI r t)) (rat 8 5) = true := by
  have v := h.hdr.field h.rate
  have w : B.R (B.r 8 5) (rat 8 5) := B.R.r 8 5 (by decide)
  have f : d.field.h ≤ (B.r 8 5).l := Nat.ble_eq.mp hf
  have le : (fieldCap (warns r) (rateI r t)).hi ≤ (rat 8 5).lo := by
    rw [←v.hi,←w.lo]
    exact_mod_cast f
  simp [atMost,v.good,w.good,le]

theorem packets (h : R d r t) (ht : d.Table keep N ps)
    (hv : ps.all (·.valid) = true) :
    ps.length=N+1 ∧ ∀ n<N+1,Packet.R ps[n]! keep (marksI r) (rateI r t) (ey2I r) n := by
  have hm : List.Forall₂ M.R d.hdr.ms (marksI r).toList := by
    rw [marksI,makeMarks_repr,Array.toList_toArray]
    exact h.hdr.ms
  have hp : Param.R d.param (rateI r t) (ey2I r) := ⟨h.pi,h.pos,h.rate,h.hdr.ey2⟩
  unfold Table Spectral run modesFor at ht
  have len : ps.length=N+1 := by rw [←ht]; simp
  refine ⟨len,?_⟩
  intro n hn
  have hi : n<ps.length := by rwa [len]
  have valid : ps[n]!.valid=true := by
    rw [getElem!_pos ps n hi]
    exact List.all_eq_true.mp hv _ (List.getElem_mem hi)
  apply packet_ok hp hm h.root h.grid keep n _ valid
  rw [←ht,list_at _ _ _ (by simp [hn]),list_at _ _ _ (by simp [hn])]
  rw [getElem!_pos _ n (by simp [hn]),List.getElem_range]

theorem retained (h : R d r t) (ht : d.Table keep N ps)
    (hv : ps.all (·.valid) = true) :
    A.R (d.site ps) (SiteQuadrature.retained r t N).1 ∧
      (SiteQuadrature.retained r t N).2 = true := by
  obtain ⟨len,items⟩ := h.packets ht hv
  let rows := Array.ofFn fun i : Fin (N+1) => row (marksI r) (rateI r t) (ey2I r) i.val
  have sz : rows.size=N+1 := Array.size_ofFn
  have atn (n : ℕ) (hn : n<N+1) : rows[n]! = row (marksI r) (rateI r t) (ey2I r) n := by
    rw [getElem!_pos _ n (by rwa [sz])]
    exact Array.getElem_ofFn _
  constructor
  · have hs : A.R (A.total (ps.map (·.site))) (sum (N+1) fun n => rows[n]!.1) := by
      apply sum_ok (by simp [len])
      intro n hn
      rw [list_at _ _ _ (by rwa [len]),atn n hn]
      exact (items n hn).site
    have v := (A.R.fromB (h.rate.times h.hdr.ey)).minus h.two
    have c := A.R.fromB ((h.density.stretch (d.k-1)).times h.hdr.clause)
    have hc : A.R (A.fromB ((d.t.stretch (d.k-1)).times d.hdr.clause))
        (mul (scale t (r.k-1)) (expectation (clauses r) logCost)) := by
      rw [←h.k]
      exact c
    exact (v.minus hc).plus hs
  · change rows.all (·.2) = true
    apply Array.all_eq_true.mpr
    intro n hn
    have lt : n<N+1 := by rwa [sz] at hn
    rw [←getElem!_pos rows n hn,atn n lt]
    exact (items n lt).valid
end R

def positive (d : Data) (ps : List Packet) :=
  ps.all (·.valid) && d.fieldTest && (A.fromB (B.r 1 (10^18))).h.below (d.site ps).l

theorem R.positive {d : Data} {r : Trial} {t : I} (h : R d r t)
    {keep : Bool} {ps : List Packet} (ht : d.Table keep 32 ps)
    (v : d.positive ps = true) : certifiesPositive r t = true := by
  simp only [Data.positive,Bool.and_eq_true] at v
  obtain ⟨hs,hv⟩ := h.retained ht v.1.1
  have lo : B.R (B.r 1 (10^18)) (rat 1 (10^18)) := by
    simpa using B.R.r 1 (10^18) (by decide)
  simp only [certifiesPositive,Bool.and_eq_true]
  exact ⟨⟨hv,(A.R.fromB lo).lt hs v.2⟩,h.field v.1.2⟩

end Data
end TrackQuadrature
