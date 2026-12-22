module
public import TrackQuadrature.ValueBall
import all TrackQuadrature.ValueBall
public import TrackReference.WindowData
import all TrackReference.WindowData
@[expose] public section


/-! Isolate the inputs common to the 23 score evaluations, including
both possible prior square roots. The remaining term is pure natural
arithmetic in the four varying entries and two band constants. -/
namespace TrackWindowScore
open ThreeSat Packet Enclosure Cascade TrackPower TrackPower.Moment TrackStability
open TrackPower.Window TrackReference.Windows
set_option maxHeartbeats 150000
set_option maxRecDepth 8192
set_option exponentiation.threshold 512

structure Frame where
  t : Q
  f : Q
  a : Q
  h : Q
  diag : Q
  polar : Q

def buildFrame (l r : Node) (a h : ℕ × ℕ) : Frame :=
  let t := l.scale.mul r.scale false
  let f := t.mul (l.factor.mul r.factor false) false
  let d : Q := ⟨a.1,a.2⟩
  let u : Q := ⟨h.1,h.2⟩
  ⟨t,f,d,u,sqrtQ d,sqrtQ u⟩

noncomputable def frame (i j : ℕ) :=
  buildFrame (n i) (m j) (p false i j) (p true i j)
noncomputable def frames (i : ℕ) := (List.range 91).map (frame i)

def Frame.root (s : Frame) (pol : Bool) := if pol then s.polar else s.diag

structure Answer where
  cost : B
  height : B
  linear : B
  squared : B

def Answer.val (x : Answer) : Value.Term :=
  ⟨x.cost.val,x.height.val,x.linear.val,x.squared.val⟩
def Answer.zero : Answer := ⟨B.zero,B.zero,B.zero,B.zero⟩
def Answer.add (a b : Answer) : Answer :=
  ⟨a.cost.add b.cost,a.height.add b.height,a.linear.add b.linear,a.squared.add b.squared⟩
instance : Inhabited Answer := ⟨Answer.zero⟩

def charge (k : Z) (cost height z w : B) : Answer :=
  let m := pick (k.mul (zhi z)) ((zhi w).smul (10^6))
  ⟨cost,height,z.scale m,w.scale (1-m)⟩

theorem charge_ok (b : Band) (cost height z w : B) :
    (charge (Z.int (2*b.eps)) cost height z w).val =
      if Value.leftSide b z.val w.val then
        ⟨cost.val,height.val,z.val,0⟩ else ⟨cost.val,height.val,0,w.val⟩ := by
  let k := (Z.int (2*b.eps)).mul (zhi z)
  let t := (zhi w).smul (10^6)
  have he : Value.leftSide b z.val w.val=true ↔ k.val≤t.val := by
    simp [decide_eq_true_eq,Value.leftSide,k,t,val_hi,Limit.scale,mul_comm w.val.hi]
    exact decide_eq_true_iff
  by_cases h : k.val≤t.val
  · have eq := pick_le h
    unfold k t at eq
    simp only [charge,eq,Nat.sub_self,scale_one,scale_zero,Answer.val,B.val_zero,if_pos (he.mpr h)]
  · have eq := pick_gt h
    unfold k t at eq
    simp only [charge,eq,Nat.sub_zero,scale_one,scale_zero,Answer.val,B.val_zero,
      if_neg (mt he.mp h)]

def level (u : ℕ) : B := B.rat (Z.pos u) (2^46)
def price (u : ℕ) : B :=
  (B.rat ⟨u,2^62⟩ (2^47)).grow (3*d/10^9+1)
def tilt (b : Band) := B.rat (Z.int b.tilt) (10^12)
def threshold (b : Band) := Z.int (2*b.eps)

theorem val_level (u : ℕ) : (level u).val = Value.precise u Tint.R := by
  simp [level,Value.precise,Tint.R]
theorem val_price (u : ℕ) : (price u).val = Value.dual ((u:ℤ)-2^62) := by
  simp [price,Value.dual,Value.precise,Z.val,Radar.S]
theorem val_tilt (b : Band) : (tilt b).val = Value.tilt b := by
  simp [tilt,Value.tilt,Value.precise]

abbrev Eval := B → Z → Frame → Q → ℕ → ℕ → ℕ → ℕ → Answer

def term (slant : B) (k : Z) (s : Frame) (root : Q) (xv vv dv u : ℕ) : Answer :=
  let x := level xv
  let v := level vv
  let g := level dv
  let r := root.into false
  let t := s.t.into false
  let f := s.f.into false
  let y := ((t.mul (r.sub x)).add (price u)).add (slant.mul f)
  let y₀ := t.mul ((s.a.into false).sub (x.mul x))
  let y₁ := t.mul ((v.mul v).sub (x.mul x))
  let z := larger B.zero (larger (y.mul y₀) (y.mul y₁))
  let w := sq (g.mul y)
  let cost := (((t.mul t).mul (sq (r.sub x))).mul (r.add (x.scale 2))).div 3
  let height := (t.mul f).mul ((s.h.into false).sub (x.mul x))
  charge k cost height z w

def run (f : Eval) (b : Band) (s : Frame) (x v g u : ℕ) : Answer :=
  f (tilt b) (threshold b) s (s.root b.pol) x v g u

theorem run_ok (b : Band) (s : Frame) (x v g u : ℕ) :
    (run term b s x v g u).val =
      Value.term b ⟨x,v,g⟩ (asBox s.t) (asBox s.f) (asBox s.a) (asBox s.h)
        (asBox (s.root b.pol)) ((u:ℤ)-2^62) := by
  simp only [run,term,threshold,charge_ok,Value.term,Value.xAt,Value.dAt,Value.vAt,
    larger_ok,val_sq,B.val_zero,B.val_add,B.val_sub,B.val_mul,B.val_scale,B.val_div,
    val_level,val_tilt,val_price,as_into,Nat.cast_ofNat] <;> rfl

noncomputable def cell (b : Band) (x v g u : Mat) (i j : ℕ) :=
  run term b (frame i j) (x i j) (v i j) (g i j) (u i j)

theorem cell_ok (b : Band) {G : Limit.Grid} {Y : Limit.Inputs}
    {x v g u : Mat} (hg : GridOK G x v g) (hy : DualOK Y u)
    (i j : ℕ) (hi : i<166) (hj : j<91) :
    (cell b x v g u i j).val =
      Value.row left right ThreeSat.Window.Seed.initial G b Y i j := by
  rw [cell,run_ok,Value.row]
  simp only [frame,buildFrame,Frame.root,hg i hi j hj,hy i hi j hj,readN,readM,
    as_mul,scale_eq,factor_eq,prior_eq _ i j hi hj]
  cases h : b.pol <;> simp only [h,if_true,Bool.false_eq_true,if_false,root_eq]
  all_goals rfl

#print axioms TrackWindowScore.cell_ok
end TrackWindowScore
