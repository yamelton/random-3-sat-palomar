module
public import TrackOrbitPanel.Moments
import all TrackOrbitPanel.Moments
@[expose] public section


/-! Preparation of the seven input fields and their checks. -/
namespace OrbitPanel
open SPA SPA.Global SPA.ThreeBox
open TrackPanels (tab tab_get)
set_option maxHeartbeats 150000
set_option maxRecDepth 8192

def edges (x : Vec) := all 64 fun i => (x i).good && (x i).l.ge0 && (x i).h.le big
def powers (x : Vec) (m : ℕ) (i : ℕ) := (x i).pow m
def allGood (x : Vec) := all 64 fun i => (x i).good

def leftOver (x : Vec) (cap : R) (mom : Moment) (m : ℕ) : R :=
  let unused := (cap.sub R.one).sub mom.lo
  (((x 63).top.pow (Nat.sub m 1)).mul unused).over 2

def factor (rate : R) (mom : Moment) (tail : R) : R :=
  let lam := rate.top.over 2
  (Exponential.fast (lam.mul (mom.pow.add tail.top)).neg).reciprocal

def inverse (x : Vec) (m : ℕ) (rate f : R) : R :=
  let lam := rate.top.over 2
  (R.one.add f).sub (Exponential.fast (lam.mul ((x 0).top.pow m)).neg)

def prepare (t : Tables) (x : Vec) (k i : ℕ) : Bool × Input :=
  let m := Nat.sub k 1
  let mom := moments t x m 256
  let cap := caps k
  let tail := leftOver x cap mom m
  let a := rate k i
  let f := factor a mom tail
  let inv := inverse x m a f
  let pow := powers x m
  let sq := fun i => (pow i).grid
  let q := a.grid
  let valid := edges x && mom.pass && tail.good && tail.h.ge0 &&
      f.below (R.one.scale 5) && inv.below cap && allGood pow
  (valid,⟨fun i => (sq i).center,fun i => (sq i).rad,fun i => (sq i).h,tail.grid.h,q.center,q.rad,inv⟩)

theorem edges_eq {x : Vec} (h : edges x=true) :
    (decide ((box x).size=64) && (box x).all (fun b => ok b && 0≤b.lo && b.hi≤unit))=true := by
  simp only [edges,all_iff,Bool.and_eq_true,Z.ge0_true,Z.le_true,big_eq,R.good_eq] at h
  refine Bool.and_eq_true_iff.mpr ⟨decide_eq_true (tab_size (fun i => (x i).asI) 64),?_⟩
  unfold box
  refine tab_all ?_
  intro i hi
  simp only [Bool.and_eq_true,decide_eq_true_eq]
  exact h i hi

theorem powers_eq (x : Vec) {m : ℕ} (hm : 0< m) (hs : m≤3) :
    (box x).map (powI · m) = box (powers x m) := by
  unfold box
  refine tab_map ?_
  intro i _
  exact (R.pow_eq _ hm hs).symm

theorem allGood_eq {x : Vec} (h : allGood x=true) : (box x).all ok=true := by
  simp only [allGood,all_iff,R.good_eq] at h
  unfold box
  exact tab_all h

theorem grids_eq (x : Vec) :
    (box x).map toGrid = tab (fun i => (x i).grid.asG) 64 := by
  unfold box
  refine tab_map ?_
  intro i _
  exact (R.grid_eq _).symm

theorem leftOver_eq (x : Vec) (k : ℕ) (mom : Moment) {m : ℕ} (hm : 1< m) (hs : m≤3) :
    (leftOver x (caps k) mom m).asI =
    overNat (mul (powI (upperPt (box x).back!) (m-1))
      (sub (sub (inverseCap k) one) mom.lo.asI)) 2 := by
  have hm' : 0< m-1 := by omega
  have hs' : m-1≤3 := by omega
  simp only [leftOver,show Nat.sub m 1 = m-1 by rfl,R.over_eq,R.mul_eq,R.pow_eq _ hm' hs',R.top_eq,R.sub_eq,caps_eq,
    R.asI_one,box,tab_back _ (by decide : 0<64)]

theorem factor_eq (a : R) (mom : Moment) (tail : R) :
    (factor a mom tail).asI = recipPos (expNeg
      (neg (mul (overNat (upperPt a.asI) 2) (add mom.pow.asI (upperPt tail.asI))))) := by
  simp only [factor,R.reciprocal_eq,Exponential.fast_eq,R.neg_eq,R.mul_eq,R.over_eq,R.top_eq,R.add_eq]

theorem inverse_eq (x : Vec) {m : ℕ} (hm : 0< m) (hs : m≤3) (a f : R) :
    (inverse x m a f).asI = sub (add one f.asI)
      (expNeg (neg (mul (overNat (upperPt a.asI) 2) (powI (upperPt (box x)[0]!) m)))) := by
  simp only [inverse,R.sub_eq,R.add_eq,R.asI_one,Exponential.fast_eq,R.neg_eq,R.mul_eq,
    R.over_eq,R.top_eq,R.pow_eq _ hm hs,box,tab_get _ (by decide : 0<64)]

end OrbitPanel


