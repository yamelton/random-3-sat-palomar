module
public import TrackOrbitPanel.Cells
import all TrackOrbitPanel.Cells
@[expose] public section


/-! Separating one image from the induction over a trajectory. -/
namespace OrbitPanel
open SPA SPA.Global SPA.ThreeBox
open TrackPanels (domain)
set_option maxHeartbeats 150000
set_option maxRecDepth 8192

structure Model where
  tables : Tables
  digits : Digits
  matrices : Matrices

structure Model.Exact (a : Model) : Prop where
  tables : a.tables.Exact
  digits : a.digits.Exact
  matrices : orbitMatrices=some a.matrices.read

def Model.next (a : Model) (k i : ℕ) (x : Vec) : Output :=
  let v := prepare a.tables x k i
  let y := transform a.digits a.matrices v.2
  ⟨v.1 && y.pass,y.vals⟩

def Model.check (a : Model) (k i : ℕ) (x y : Vec) : Bool :=
  let z := a.next k i x
  z.pass && sameBox z.vals y

theorem prepared_cap (t : Tables) (x : Vec) (k i : ℕ) (h : (prepare t x k i).1=true) :
    below (prepare t x k i).2.inv.asI (inverseCap k)=true := by
  let m := Nat.sub k 1
  let mom := moments t x m 256
  let cap := caps k
  let tail := leftOver x cap mom m
  let a := rate k i
  let f := factor a mom tail
  let iv := inverse x m a f
  let pow := powers x m
  change (edges x && mom.pass && tail.good && tail.h.ge0 &&
      f.below (R.one.scale 5) && iv.below cap && allGood pow)=true at h
  simp only [Bool.and_eq_true] at h
  have b := h.1.2
  rw [R.below_eq] at b
  simp only [prepare]
  exact (congrArg (below iv.asI) (caps_eq k)).symm.trans b

theorem Model.image {a : Model} (ha : a.Exact) {k : ℕ} (hk : k=3 ∨ k=4)
    {i : ℕ} {x y : Vec} (h : a.check k i x y=true) :
    ∃ v, orbitImage a.matrices.read (domain k i) (box x) = some (box y,v) ∧
      below v (inverseCap k)=true := by
  let v := prepare a.tables x k i
  let z := transform a.digits a.matrices v.2
  change (v.1 && z.pass && sameBox z.vals y)=true at h
  simp only [Bool.and_eq_true] at h
  have h₁ := prepare_eq ha.tables x hk i h.1.1
  have h₂ := transform_eq ha.digits a.matrices v.2 h₁ h.1.2
  refine ⟨v.2.inv.asI,?_,prepared_cap a.tables x k i h.1.1⟩
  rw [← sameBox_eq h.2]
  exact h₂

def slackPrefix (x y : Vec) (n : ℕ) : Z :=
  iter n big fun i s =>
    let a := x i
    let b := y i
    let u := bif (Z.pos 0).lt b.l then s.lower (a.l.sub b.l) else s
    u.lower (b.h.sub a.h)

def slack (x y : Vec) := R.point (slackPrefix x y 64)

private def slackBody (x y : ThreeBox.Box) (i : ℕ) (s : ℤ) : Id (ForInStep ℤ) :=
  if y[i]!.lo>0 then
    .yield (min (min s (x[i]!.lo-y[i]!.lo)) (y[i]!.hi-x[i]!.hi))
  else .yield (min s (y[i]!.hi-x[i]!.hi))

private theorem slack_repr (x y : ThreeBox.Box) :
    membershipSlack x y =
      let s := forIn (m:=Id) [:x.size] unit (slackBody x y)
      (⟨s,s⟩ : I) := rfl

theorem slack_eq (x y : Vec) : membershipSlack (box x) (box y) = (slack x y).asI := by
  let a := fun n => (slackPrefix x y n).val
  have h : forIn (m:=Id) [:64] unit (slackBody (box x) (box y)) = a 64 := by
    have e : unit = a 0 := big_eq.symm
    rw [e]
    refine advanceZero _ a _ ?_
    intro i hi
    simp only [slackBody,box,TrackPanels.tab_get _ hi,a,slackPrefix,iter_succ,Z.val_lower,
      Z.val_sub,Bool.cond_eq_ite,Z.lt_true,Z.val_pos,Nat.cast_zero]
    by_cases q : (y i).l.val>0
    · simp only [show (y i).asI.lo>0 from q,show 0<(y i).l.val from q,↓reduceIte,Z.val_lower,Z.val_sub]
      rfl
    · simp only [show ¬(y i).asI.lo>0 from q,show ¬0<(y i).l.val from q,↓reduceIte]
      rfl
  rw [slack_repr,show (box x).size=64 from tab_size _ _,h]
  rfl

def imageCut (k : ℕ) := ratio (bif Nat.beq k 3 then 6 else 19) 10000000
def entryCut := ratio 1 100000000

theorem imageCut_eq (k : ℕ) : (imageCut k).asI = rat (if k=3 then 6 else 19) (10^7) := by
  simp only [imageCut,ratio_eq,Bool.cond_eq_ite,Nat.beq_eq]
  split <;> rfl

theorem entryCut_eq : entryCut.asI = rat 1 (10^8) := by rw [entryCut,ratio_eq]; rfl

end OrbitPanel

