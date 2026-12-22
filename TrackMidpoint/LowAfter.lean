module
public import TrackMidpoint.LowLink
import all TrackMidpoint.LowLink
public import TrackMidpoint.LowScale
import all TrackMidpoint.LowScale
public import TrackBatch.Gram
import all TrackBatch.Gram
@[expose] public section


/-! Final bridge for the exact reduced test. All 830² ordered entries of
the original fixed-point grid are recovered before the Gram replay. -/
namespace TrackMidpoint.Low
open ThreeSat Packet Radar Cascade TrackBatch TrackPower.Dense
open TrackPower.Window (GridOK)
set_option maxHeartbeats 300000
set_option maxRecDepth 8192
set_option exponentiation.threshold 2048

def FactorOK (d : Mat) (i : Nat) (u : Factor) :=
  u.d = d (i/5) (i%5) ∧ (u.m:Int) = fNum left right (i/5) (i%5) * u.d

theorem factor_ok (d : Mat) (i : Nat) (u : Factor)
    (hd : u.d = d (i/5) (i%5))
    (hm : (u.m:Int) = fNum left right (i/5) (i%5) * u.d) :
    FactorOK d i u := ⟨hd,hm⟩

def RowOK (gap theta : Nat) (U : Nat → Factor) (J : Mat) (i z : Nat) :=
  assemble 64 (code gap theta U J i) 830 0 = (z,true)

def Parameters (b : Band) (gap theta : Nat) :=
  (gap:Int) = Limit.scale-b.eps ∧ (theta:Int) = b.theta1

theorem left_size : left.size = 166 := by decide +kernel

theorem factors {G : Limit.Grid} {x v d : Mat} (hg : GridOK G x v d)
    {U : Nat → Factor} (hu : Index.Segment (FactorOK d) 0 830 U) {i : Nat} (hi : i < 830) :
    ((U i).d:Int) = (Limit.getAt G (i/Cascade.first) (i%Cascade.first)).d ∧
    ((U i).m:Int) = Linear.val (hvec left right G) i := by
  obtain ⟨hd,hm⟩ := Index.atIndex hu i hi
  have he := hg (i/5) (by omega) (i%5) (by omega)
  have hn : i < left.size*Cascade.first := by rw [left_size]; exact hi
  rw [hvec,Linear.val_tab _ hn,piece,Cascade.first,he,hm,hd]
  exact ⟨rfl,rfl⟩

theorem grid_entry {A : Chart} {F : Forms} {G : Limit.Grid} {x v d J : Mat} {b : Band}
    {gap theta : Nat} {U : Nat → Factor} {W : Nat → Nat}
    (hb : Parameters b gap theta)
    (hg : GridOK G x v d) (hu : Index.Segment (FactorOK d) 0 830 U)
    (hj : ReducedOK A F b.r J)
    (hw : Index.Segment (RowOK gap theta U J) 0 830 W)
    (i : Nat) (hi : i < 830) (j : Nat) (hj' : j < 830) :
    Gram.decode (lane W) i j = after G b (reduced A F b.r) (hvec left right G) i j := by
  have he := row_ok (rows:=W) (i:=i) (n:=830) (g:=code gap theta U J)
    (Index.atIndex hw i hi) j hj'
  have hu₁ := factors hg hu hi
  have hu₂ := factors hg hu hj'
  have h := code_eq he.2.1
  rw [hb.1,hb.2,hu₁.1,hu₁.2,hu₂.1,hu₂.2,hj i hi j hj'] at h
  rw [Gram.decode,he.1]
  exact h

theorem check {A : Chart} {F : Forms} {G : Limit.Grid} {x v d J : Mat} {b : Band}
    {gap theta : Nat} {U : Nat → Factor} {W : Nat → Nat} {p : Gram.Plan}
    (hb : Parameters b gap theta)
    (hg : GridOK G x v d) (hu : Index.Segment (FactorOK d) 0 830 U)
    (hj : ReducedOK A F b.r J)
    (hw : Index.Segment (RowOK gap theta U J) 0 830 W)
    (hp : Gram.verify (lane W) 830 (2^45) (2^32) p = true) :
    lowCheck A left right G b F = true := by
  rw [lowCheck,left_size]
  exact Gram.replay_of_eq _ _ _ _ _ hp (grid_entry hb hg hu hj hw)

#print axioms check
end TrackMidpoint.Low
