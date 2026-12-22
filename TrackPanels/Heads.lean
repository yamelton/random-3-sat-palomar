module
public import TrackPanels.Interpolation
import all TrackPanels.Interpolation
@[expose] public section


/-! Guards and individual head tests for a group of rows. -/
namespace TrackPanels
open SPA SPA.Global SPA.ThreeBox

set_option maxHeartbeats 500000
set_option maxRecDepth 8192

variable {k i j : ℕ} {a : Box} {v : I}

def ceiling (k j : ℕ) : ℚ := if j=0 then 1/2 else (groupCap k-1)/(2*((j:ℚ)+1))

theorem ceiling_round (k j : ℕ) :
    qEncloses (boundOf (inverseCap k) (j+1)) (ceiling k j) := by
  by_cases z : j=0
  · subst j
    simp only [boundOf,ceiling,if_true]
    simpa only [Nat.cast_one,Nat.cast_ofNat,Nat.reduceAdd] using
      q_rat 1 (by decide : 0 < (2:ℕ))
  · have t := q_div (q_sub (q_cap k) q_one) (show 0<2*(j+1) by omega)
    rw [ceiling,if_neg z,boundOf,if_neg (by omega : j+1 ≠ 1)]
    push_cast at t
    exact t

theorem Profile.covers (p : Profile) (k : ℕ) (hj : j<headSize) : room j ≤ ceiling k j := by
  unfold ceiling
  split
  · next e =>
      subst j
      have h := p.first.1
      have q : 2*(quota 0:ℚ) ≤ 2048 := by exact_mod_cast h
      rw [room]
      linarith
  · exact p.room_cap k hj

private theorem min_bound {v w : I} {x : ℚ} (hv : ok v=true) (hw : ok w=true)
    (hx : x ≤ qHi v) (hy : x ≤ qHi w) : x ≤ qHi (minI v w) := by
  simp only [qHi,minI,hv,hw,Bool.and_self,if_true,Int.cast_min,←min_div_div_right unit_pos.le]
  exact le_min hx hy

private theorem min_ok {v w : I} (hv : ok v=true) (hw : ok w=true) : ok (minI v w)=true := by
  simp only [minI,hv,hw,Bool.and_self,if_true]
  apply decide_eq_true
  exact min_le_min (of_decide_eq_true hv) (of_decide_eq_true hw)

private theorem capped {x : ℚ} (p : Profile) (hj : j<headSize)
    (hv : qEncloses v x) (t : x≤room j) (k : ℕ) :
    ok (capHead (inverseCap k) (j+1) v) = true ∧
    x ≤ qHi (capHead (inverseCap k) (j+1) v) := by
  have B := ceiling_round k j
  have U := q_upper (q_valid hv)
  exact ⟨min_ok (q_valid U) (q_valid B),
    min_bound (q_valid U) (q_valid B) (hv.2.trans U.2) (t.trans ((p.covers k hj).trans B.2))⟩

theorem Matches.guards (m : Matches k i j v) (p : Profile) (hj : j<headSize) :
    headOK v (capHead (inverseCap k) (j+1) v)=true := by
  obtain ⟨x,y,_,_,r,pos,_,inside⟩ := m
  have t := capped p hj inside r k
  have le := inside.1.trans t.2
  have c := (div_le_div_iff_of_pos_right unit_pos).mp le
  simp only [headOK,q_valid inside,t.1,decide_eq_true pos,decide_eq_true (Int.cast_le.mp c),
    Bool.and_self]

theorem Matches.sampleValid (m : Matches k i j v) : ok v=true := by
  obtain ⟨_,_,_,_,_,_,_,inside⟩ := m
  exact q_valid inside

theorem Matches.small (m : Matches k i j v) : qLo v ≤ room j := by
  obtain ⟨_,_,_,_,t,_,_,q⟩ := m
  exact q.1.trans t

def bottom (a : Box) (j : ℕ) := lowerPt (sample a j)
def clipped (k : ℕ) (a : Box) (j : ℕ) := capHead (inverseCap k) (j+1) (sample a j)
def top (k : ℕ) (a : Box) (j : ℕ) := upperPt (clipped k a j)

theorem Matches.top_nonneg (m : Matches k i j (sample a j)) (p : Profile)
    (hj : j<headSize) : 0 ≤ (top k a j).lo := by
  obtain ⟨_,y,_,hy,r,_,_,inside⟩ := m
  have t := capped p hj inside r k
  have h := hy.trans_le t.2
  have z : 0 < ((clipped k a j).hi:ℚ) :=
    (div_pos_iff_of_pos_right unit_pos).mp h
  have zz : 0 < (clipped k a j).hi := by exact_mod_cast z
  simp only [top,clipped,upperPt,t.1,if_true]
  exact zz.le

theorem Matches.head (m : Matches k i j (sample a j)) (p : Profile) (hj : j<headSize)
    {b : MomentBounds} (low : b.lower[j]! = bottom a j) (high : b.upper[j]! = top k a j) :
    headTest k D (faces k i) b j = true := by
  obtain ⟨x,y,e,hy,r,pos,lower,inside⟩ := m
  have t := capped p hj inside r k
  have yb : (if j=0 then y else min y ((groupCap k-1)/(2*((j:ℚ)+1)))) ≤ y := by
    split
    · exact le_rfl
    · exact min_le_left _ _
  have lh : qLo b.lower[j]! = qLo (sample a j) := by
    simp only [low,bottom,lowerPt,q_valid inside,if_true,qLo]
  have uh : qHi b.upper[j]! = qHi (clipped k a j) := by
    simp only [high,top,clipped,upperPt,t.1,if_true,qHi]
  have lok : ok b.lower[j]! = true := low ▸ q_valid (q_lower (q_valid inside))
  have uok : ok b.upper[j]! = true := high ▸ q_valid (q_upper t.1)
  simp only [headTest,e,decide_eq_true_eq]
  refine ⟨?_,lh.trans_le lower,yb.trans (t.2.trans_eq uh.symm),(hy.trans_le t.2).trans_eq uh.symm,
    q_range lok,q_range uok⟩
  rw [lh,qLo]
  exact div_nonneg (by exact_mod_cast pos) unit_pos.le

structure ForGroup (k i : ℕ) (a : Box) : Prop where
  prof : Profile
  supp : Support a
  terms : ∀ j < headSize, Matches k i j (sample a j)

theorem ForGroup.first (g : ForGroup k i a) : 0 < (bottom a 0).lo := by
  have ok := (g.terms 0 (by decide)).sampleValid
  simp only [bottom,lowerPt,ok,if_true]
  simp only [sample,interpolated,g.prof.first.2.1,g.prof.first.2.2]
  exact g.supp.first

end TrackPanels

