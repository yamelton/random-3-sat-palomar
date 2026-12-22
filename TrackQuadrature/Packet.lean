module
public import TrackQuadrature.Columns
import all TrackQuadrature.Columns
public import TrackQuadrature.Grid
import all TrackQuadrature.Grid
@[expose] public section


/-! A packet contains a signed site sum, the damping validity bit and,
when requested, the individual weights used by moment reconstruction. -/
namespace TrackQuadrature
open SPA
set_option maxHeartbeats 800000
set_option maxRecDepth 8192
set_option exponentiation.threshold 512

open SiteQuadrature

structure Param where
  pi : B
  rate : B
  ey2 : B
  deriving Inhabited, Repr, DecidableEq

structure Param.R (p : Param) (rate ey2 : I) : Prop where
  pi : B.R p.pi SPA.pi
  pos : 0 < p.pi.l
  rate : B.R p.rate rate
  ey2 : B.R p.ey2 ey2

structure Mode where
  n : ℕ
  mass : List B
  deriving Inhabited, Repr, DecidableEq

structure Column where
  j : ℕ
  g : G
  v : List A
  deriving Inhabited, Repr, DecidableEq

def prepMode (ms : List M) (n : ℕ) : Mode := ⟨n,amplitudes ms n⟩
def prepColumn (ms : List M) (root : B) (j : ℕ) : Column :=
  ⟨j,gridLine root j,angles ms j⟩

structure Spot where
  valid : Bool
  site : A
  psi : B
  wt : B
  deriving Inhabited, Repr, DecidableEq

def nodeTerm (p : Param) (m : Mode) (s : Column) (psi g w : B) :=
  if m.n=0 && s.j=0 then
    (A.fromB ((((p.rate.times p.ey2).stretch 2).quo p.pi).over 64)).turn
  else if m.n=0 then
    (A.mass g ((A.fromB psi).minus A.o)).over (if s.j=0 then 64 else 32)
  else A.fromB w

def spot (p : Param) (m : Mode) (s : Column) : Spot :=
  let v := dot m.mass s.v
  let psi := damp p.rate v
  let g := coeff p.pi s.g s.j m.n
  let w := g.timesOver psi (if s.j=0 then 64 else 32)
  ⟨dampOK p.rate v,nodeTerm p m s psi g w,psi,w⟩

def psis (ms : Array Mark) (rate : I) (n : ℕ) := (columns ms n).map (SiteQuadrature.damp rate)
def wtI (psi : I) (n j : ℕ) := overNat (mul (weight n j) psi) (if j=0 then 64 else 32)

theorem psis_size (ms : Array Mark) (rate : I) (n : ℕ) : (psis ms rate n).size=1025 := by
  simp [psis,(columns_eq ms n).1]

structure Spot.R (a : Spot) (rate ey2 v : I) (n j : ℕ) : Prop where
  psi : B.R a.psi v
  wt : B.R a.wt (wtI v n j)
  site : A.R a.site (nodeValue rate ey2 v n j)

private theorem term_ok {p : Param} {r e v : I} (hp : Param.R p r e) (m : Mode) (s : Column)
    {psi g w : B} (hv : B.R psi v) (hg : B.R g (weight m.n s.j)) (hw : B.R w (wtI v m.n s.j)) :
    A.R (nodeTerm p m s psi g w) (nodeValue r e v m.n s.j) := by
  let d := if s.j=0 then 64 else 32
  have hd : 0<d := by unfold d; split <;> decide
  unfold nodeTerm nodeValue
  dsimp only
  split
  · next h =>
      simp only [Bool.and_eq_true,decide_eq_true_eq] at h
      rw [if_pos h.2]
      exact (A.R.fromB ((((hp.rate.times hp.ey2).stretch 2).quo hp.pi hp.pos).over
        (by decide : 0<64))).turn
  split
  · next h =>
      exact (A.R.mass hg ((A.R.fromB hv).minus A.R.o)).over hd
  · exact A.R.fromB hw

theorem spot_ok {p : Param} {r e : I} (hp : Param.R p r e) {l : List M} {ms : Array Mark}
    (hm : List.Forall₂ M.R l ms.toList) {root : B}
    (hr : B.R root (expNeg (neg (overNat pi 16)))) (n j : ℕ) (hj : j<1025)
    (hg : gridOK root j = true)
    (h : (spot p (prepMode l n) (prepColumn l root j)).valid = true) :
    Spot.R (spot p (prepMode l n) (prepColumn l root j)) r e (psis ms r n)[j]! n j := by
  have eq : (psis ms r n)[j]! = SiteQuadrature.damp r (columns ms n)[j]! := by
    have lt : j < (columns ms n).size := by rwa [(columns_eq ms n).1]
    simp [psis,getElem!_pos,lt]
  rw [eq]
  have hv := damp_ok hp.rate (dot_ok hm n j hj) h
  have hw := coeff_ok hp.pi hp.pos (gridLine_ok hr j hj hg) n
  have d : 0<(if j=0 then 64 else 32) := by split <;> decide
  have hs := hw.timesOver hv d
  exact ⟨hv,hs,term_ok hp (prepMode l n) (prepColumn l root j) hv hw hs⟩

structure Packet where
  valid : Bool
  site : A
  first : B
  ws : List B
  deriving Inhabited, Repr, DecidableEq

def packet (keep : Bool) (xs : List Spot) : Packet :=
  ⟨xs.all (·.valid),A.total (xs.map (·.site)),
    if keep then (xs.headD default).psi else B.z,
    if keep then xs.map (·.wt) else []⟩

def Packet.join (a b : Packet) : Packet :=
  ⟨a.valid && b.valid,a.site.plus b.site,if a.ws.isEmpty then b.first else a.first,a.ws++b.ws⟩

private theorem plus_assoc (x y z : A) : (x.plus y).plus z = x.plus (y.plus z) := by
  simp [A.plus,D.plus,Nat.add_assoc]

theorem total_append (xs ys : List A) : A.total (xs++ys) = (A.total xs).plus (A.total ys) := by
  have shift (x y : A) (l : List A) :
      l.foldl A.plus (x.plus y) = x.plus (l.foldl A.plus y) := by
    induction l generalizing y with
    | nil => rfl
    | cons a _ ih => rw [List.foldl_cons,plus_assoc,ih,List.foldl_cons]
  have z (x : A) : x.plus A.z = x := by simp [A.plus,D.plus,A.z,A.fromB,B.z,D.ofNat]
  unfold A.total
  rw [List.foldl_append,←shift,z]

theorem packet_append (keep : Bool) (xs ys : List Spot) :
    packet keep (xs++ys) = (packet keep xs).join (packet keep ys) := by
  simp only [packet,Packet.join,List.all_append,List.map_append,total_append]
  cases keep <;> cases xs <;> simp

def collect (keep : Bool) (p : Param) (m : Mode) (cs : List Column) :=
  packet keep (cs.map (spot p m))

theorem collect_append (keep : Bool) (p : Param) (m : Mode) (a b : List Column) :
    collect keep p m (a++b) = (collect keep p m a).join (collect keep p m b) := by
  rw [collect,List.map_append,packet_append]
  rfl

end TrackQuadrature
