module
public import TrackOrbitPanel.Ready
import all TrackOrbitPanel.Ready
@[expose] public section


/-! Reconstruction of the printed domains from two words of 32 bit
digits and one iteration count. -/
namespace OrbitPanel
open SPA SPA.Global SPA.ThreeBox
open TrackPanels (tab tab_get row domain)
set_option maxHeartbeats 150000
set_option maxRecDepth 8192

structure Cell where
  l : ℕ
  h : ℕ
  steps : ℕ
  deriving Inhabited, Repr

namespace Cell

def test (c : Cell) (p : PanelChecks.Panel) : Bool :=
  Nat.beq c.steps p.entry &&
    all 64 (fun i => Nat.beq (lane 32 c.l i) p.lower[i]! && Nat.beq (lane 32 c.h i) p.upper[i]!)

def outer (c : Cell) (i : ℕ) : R :=
  ⟨(ratio (lane 32 c.l i) 1000000000).l,(ratio (lane 32 c.h i) 1000000000).h⟩

def inner (c : Cell) (i : ℕ) : R :=
  ⟨(ratio (lane 32 c.l i) 1000000000).h,(ratio (lane 32 c.h i) 1000000000).l⟩

theorem digits {c : Cell} {p : PanelChecks.Panel} (h : c.test p=true) {i : ℕ} (hi : i<64) :
    (ratio (lane 32 c.l i) 1000000000).asI=TrackPanels.lo p i ∧
    (ratio (lane 32 c.h i) 1000000000).asI=TrackPanels.hi p i := by
  simp only [test,Bool.and_eq_true,all_iff,Nat.beq_eq] at h
  obtain ⟨l,u⟩ := h.2 i hi
  rw [l,u,ratio_eq,ratio_eq]
  exact ⟨rfl,rfl⟩

theorem outer_eq {c : Cell} {k i : ℕ} (h : c.test (row k i)=true) :
    (domain k i).box = box c.outer := by
  refine tab_ext (a:=TrackPanels.outer (row k i)) Array.size_ofFn ?_
  intro j hj
  rw [TrackPanels.outer_get _ hj]
  have hl (x : R) : x.l.val=x.asI.lo := rfl
  have hh (x : R) : x.h.val=x.asI.hi := rfl
  simp only [outer,R.asI_mk,hl,hh,(digits h hj).1,(digits h hj).2,TrackPanels.outside]

theorem inner_eq {c : Cell} {k i : ℕ} (h : c.test (row k i)=true) :
    (domain k i).inner = box c.inner := by
  refine tab_ext (a:=TrackPanels.innerBox (row k i)) Array.size_ofFn ?_
  intro j hj
  rw [TrackPanels.inner_get _ hj]
  have hl (x : R) : x.l.val=x.asI.lo := rfl
  have hh (x : R) : x.h.val=x.asI.hi := rfl
  simp only [inner,R.asI_mk,hl,hh,(digits h hj).1,(digits h hj).2,TrackPanels.inside]

theorem steps_eq {c : Cell} {k i : ℕ} (h : c.test (row k i)=true) :
    (domain k i).entry=c.steps := by
  simp only [test,Bool.and_eq_true,Nat.beq_eq] at h
  exact h.1.symm

end Cell

def initial (t : Tables) (i : ℕ) := ratio 1 (Nat.pow 2 (t.order i))

theorem initial_eq {t : Tables} (ht : t.Exact) :
    orders.map (fun h => rat 1 (2^h)) = box (initial t) := by
  rw [ht.orders_eq]
  unfold box
  refine tab_map ?_
  intro i _
  rw [initial,ratio_eq]
  simp only [show Nat.pow 2 (t.order i) = 2^(t.order i) by rfl,Nat.cast_pow,
    Nat.cast_ofNat,Nat.cast_one]

structure Tape where
  l : ℕ
  h : ℕ
  deriving Inhabited, Repr

def Tape.vec (t : Tape) (i : ℕ) : R :=
  R.positive (Nat.shiftLeft (lane 64 t.l i) 324) (Nat.shiftLeft (lane 64 t.h i) 324)

def sameBox (x y : Vec) : Bool :=
  all 64 fun i => (x i).l.le (y i).l && (y i).l.le (x i).l &&
      (x i).h.le (y i).h && (y i).h.le (x i).h

theorem sameBox_eq {x y : Vec} (h : sameBox x y=true) : box x=box y := by
  simp only [sameBox,all_iff,Bool.and_eq_true,Z.le_true] at h
  unfold box
  refine tab_congr ?_
  intro i hi
  obtain ⟨⟨⟨a,b⟩,c⟩,d⟩ := h i hi
  simp only [R.asI,le_antisymm a b,le_antisymm c d]

end OrbitPanel
