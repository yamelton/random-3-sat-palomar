module
public import TrackOrbitPanel.Quick
import all TrackOrbitPanel.Quick
@[expose] public section


set_option exponentiation.threshold 512
set_option Elab.async false

/-! The squared nonnegative moments for the k = 3 family, including outward rounding and the interpolation correction. -/
namespace OrbitPanel.Speed
open SPA SPA.Global
set_option maxHeartbeats 150000
set_option maxRecDepth 8192
namespace PositiveMoment
structure Bounds where
  l : ℕ
  h : ℕ

def unit := Nat.pow 2 384

def lowMul (a b : ℕ) := Nat.shiftRight (Nat.mul a b) 384
def highMul (a b : ℕ) := up (Nat.mul a b) 384

def interpPos (x : Vec) (s : Seg) : Bounds :=
  bif Nat.beq s.l s.u then ⟨(x s.l).l.nat,(x s.l).h.nat⟩ else
    let a := x s.l
    let b := x s.u
    let l := Nat.add (Nat.mul a.l.nat s.a) (Nat.mul b.l.nat s.b)
    let h := Nat.add (Nat.mul a.h.nat s.a) (Nat.mul b.h.nat s.b)
    let E := highMul s.c.h.nat (x s.p).h.nat
    ⟨Nat.sub (Nat.div l s.den) E,low unit (Nat.div (Nat.add h (Nat.sub s.den 1)) s.den)⟩

structure Summary where
  pass : Bool
  l : ℕ
  x : ℕ
  y : ℕ

def stats (t : Tables) (x : Vec) (n : ℕ) : Summary :=
  iter n ⟨true,0,0,0⟩ fun i s =>
    let w := interpPos x (t.seg i)
    let total := Nat.add s.l w.l
    let yes := s.pass && Nat.ble w.l w.h
    bif Nat.ble 1 i then
      ⟨yes,total,Nat.add s.x (lowMul w.h w.h),Nat.add s.y (highMul w.h w.h)⟩
    else ⟨yes,total,s.x,s.y⟩

def Summary.toMoment (s : Summary) : Moment :=
  ⟨s.pass,R.positive s.l s.l,R.positive s.x s.y⟩

def square (x : Vec) (i : ℕ) : R :=
  bif Nat.ble 64 i then powers x 2 i else
  let v := x i
  R.positive (lowMul v.l.nat v.l.nat) (highMul v.h.nat v.h.nat)

def preparePos (t : Tables) (x : Vec) (i : ℕ) : Bool × Input :=
  let mom := (stats t x 256).toMoment
  let cap := caps 3
  let tail := leftOver x cap mom 2
  let a := rate 3 i
  let f := factor a mom tail
  let inv := inverse x 2 a f
  let pow := square x
  let sq := fun i => (pow i).grid
  let q := a.grid
  let valid := edges x && all 64 (fun j => Nat.beq (x j).l.n 0) &&
      mom.pass && tail.good && tail.h.ge0 &&
      f.below (R.one.scale 5) && inv.below cap && allGood pow
  (valid,⟨fun i => (sq i).center,fun i => (sq i).rad,fun i => (sq i).h,tail.grid.h,q.center,q.rad,inv⟩)


end PositiveMoment
end OrbitPanel.Speed

namespace OrbitPanel.Speed.PositiveMoment
open SPA SPA.Global
set_option maxHeartbeats 150000
set_option maxRecDepth 8192

structure Valid (x : R) (l h : ℕ) : Prop where
  low : x.l.val=l
  high : x.h.val=h
  ord : l≤h

theorem Valid.good {x : R} {l h : ℕ} (a : Valid x l h) : x.good=true := by
  rw [R.good,Z.le_true,a.low,a.high]
  exact_mod_cast a.ord

theorem Valid.nn {x : R} {l h : ℕ} (a : Valid x l h) : x.l.ge0=true := by
  rw [Z.ge0_true,a.low]
  exact Int.natCast_nonneg _

theorem positive {l h : ℕ} (ord : l≤h) : Valid (R.positive l h) l h :=
  ⟨Z.val_pos _,Z.val_pos _,ord⟩

theorem signed {x : R} (g : x.good=true) (p : x.l.ge0=true) : Valid x x.l.nat x.h.nat := by
  rw [R.good,Z.le_true] at g
  rw [Z.ge0_true] at p
  constructor <;> simp only [Z.nat_eq] <;> omega

theorem Valid.same {x : R} {l h : ℕ} (a : Valid x l h) : x.l.nat=l ∧ x.h.nat=h :=
  ⟨(pos_val a.low).1,(pos_val a.high).1⟩

theorem below_mul {a b c d : ℕ} (l : a≤c) (h : b≤d) : lowMul a b ≤ highMul c d := by
  change (a*b) >>> 384 ≤ up (c*d) 384
  rw [up_eq,Nat.shiftRight_eq_div_pow,Nat.shiftRight_eq_div_pow]
  exact Nat.div_le_div_right ((Nat.mul_le_mul l h).trans (Nat.le_add_right _ _))

theorem below_div {a b n : ℕ} (h : a≤b) :
    Nat.div a n ≤ Nat.div (Nat.add b (Nat.sub n 1)) n :=
  Nat.div_le_div_right (h.trans (Nat.le_add_right _ _))

theorem left_id (n : ℕ) : lowMul unit n=n := by
  change (2^384*n) >>> 384=n
  rw [Nat.shiftRight_eq_div_pow,Nat.mul_div_cancel_left _ (by decide)]

theorem up_ident (b n : ℕ) : up (Nat.mul (Nat.pow 2 b) n) b=n := by
  have hp : 0<2^b := by positivity
  rw [up_eq,nmul,show Nat.pow 2 b=2^b from rfl,Nat.shiftRight_eq_div_pow,add_comm,
    Nat.add_mul_div_left _ _ hp,Nat.div_eq_of_lt (by omega : 2^b-1<2^b),Nat.zero_add]

theorem right_id (n : ℕ) : highMul unit n=n := up_ident _ _

theorem floor_eq {z : Z} {n : ℕ} (h : z.val=n) (b : ℕ) :
    z.floor b=Z.pos (Nat.shiftRight n b) := by
  simp only [Z.floor,(pos_val h).1,(pos_val h).2,up_zero,Z.pos]

theorem ceil_eq {z : Z} {n : ℕ} (h : z.val=n) (b : ℕ) :
    z.ceil b=Z.pos (up n b) := by
  simp [Z.ceil,Z.pos,h]

theorem low_div {z : Z} {n : ℕ} (h : z.val=n) (b : ℕ) (hb : 0<b) :
    z.downDiv b=Z.pos (Nat.div n b) := by
  have E : Nat.div (Nat.add 0 (Nat.sub b 1)) b=0 :=
    Nat.div_eq_of_lt (by rw [nadd,nsub]; omega)
  simp only [Z.downDiv,(pos_val h).1,(pos_val h).2,E,Z.pos]

theorem high_div {z : Z} {n : ℕ} (h : z.val=n) (b : ℕ) :
    z.upDiv b=Z.pos (Nat.div (Nat.add n (Nat.sub b 1)) b) := by
  have d : z.neg.debt=n := (pos_val h).1
  have e : z.neg.nat=0 := (pos_val h).2
  rw [Z.upDiv,Z.downDiv,d,e,Z.neg]
  change (⟨_,0/b⟩ : Z)=_
  rw [Nat.zero_div]
  rfl

end OrbitPanel.Speed.PositiveMoment

namespace OrbitPanel.Speed.PositiveMoment
open SPA SPA.Global
set_option maxHeartbeats 150000
set_option maxRecDepth 8192

variable {x y : R} {l h a b : ℕ}

theorem Valid.scale (hx : Valid x l h) (n : ℕ) :
    Valid (x.scale n) (Nat.mul l n) (Nat.mul h n) := by
  simp only [R.scale,hx.good,Bool.cond_true]
  constructor
  · rw [Z.val_times,hx.low,nmul,Nat.cast_mul]
  · rw [Z.val_times,hx.high,nmul,Nat.cast_mul]
  · exact Nat.mul_le_mul_right _ hx.ord

theorem Valid.add (hx : Valid x l h) (hy : Valid y a b) :
    Valid (x.add y) (Nat.add l a) (Nat.add h b) := by
  simp only [R.add,hx.good,hy.good,Bool.and_self,Bool.cond_true]
  constructor
  · rw [Z.val_add,hx.low,hy.low,nadd,Nat.cast_add]
  · rw [Z.val_add,hx.high,hy.high,nadd,Nat.cast_add]
  · exact Nat.add_le_add hx.ord hy.ord

theorem Valid.top (hx : Valid x l h) : Valid x.top h h := by
  simp only [R.top,hx.good,Bool.cond_true,R.point]
  exact ⟨hx.high,hx.high,le_rfl⟩

theorem Valid.over (hx : Valid x l h) {d : ℕ} (hd : 0<d) :
    Valid (x.over d) (Nat.div l d) (Nat.div (Nat.add h (Nat.sub d 1)) d) := by
  have E : Nat.ble 1 d=true := Nat.ble_eq.mpr hd
  simp only [R.over,hx.good,E,Bool.and_self,Bool.cond_true,low_div hx.low _ hd,high_div hx.high]
  exact positive (below_div hx.ord)

theorem Valid.multiply (hx : Valid x l h) (hy : Valid y a b) :
    x.mul y=R.positive (lowMul l a) (highMul h b) := by
  have L : (x.l.mul y.l).val=Nat.mul l a := by rw [Z.val_mul,hx.low,hy.low,nmul,Nat.cast_mul]
  have H : (x.h.mul y.h).val=Nat.mul h b := by rw [Z.val_mul,hx.high,hy.high,nmul,Nat.cast_mul]
  simp only [R.mul,hx.good,hy.good,Bool.and_self,Bool.not_true,Bool.cond_false,R.raw,hx.nn,hy.nn,
    Bool.cond_true,floor_eq L,ceil_eq H]
  rfl

theorem Valid.sqr (hx : Valid x l h) :
    x.pow 2=R.positive (lowMul l l) (highMul h h) := by
  have U : Valid R.one unit unit := positive le_rfl
  change R.one.mul (x.mul x)=_
  rw [hx.multiply hx,U.multiply (positive (below_mul hx.ord hx.ord)),left_id,right_id]

theorem Valid.lowOnly (hx : Valid x l h) (e : x.l=Z.pos l) :
    x.bottom=R.positive l l := by
  simp only [R.bottom,hx.good,Bool.cond_true,e]
  rfl

theorem Valid.leftShift (hx : Valid x l h) (n : ℕ) :
    let w := (x.add ⟨(Z.pos n).neg,Z.pos 0⟩).clamp (Z.pos 0) big
    w.l=Z.pos (Nat.sub l n) ∧ w.h.val=OrbitPanel.low unit h := by
  let y : R := ⟨(Z.pos n).neg,Z.pos 0⟩
  have Y : y.good=true := by simp [y,R.good]
  have T : (x.add y).good=true := by
    simp only [R.add,hx.good,Y,Bool.and_self,Bool.cond_true]
    simp only [R.good,Z.le_true,Z.val_add,hx.low,hx.high]
    simp only [y,Z.val_neg,Z.val_pos]
    have s := hx.ord
    omega
  change ((x.add y).clamp (Z.pos 0) big).l=_ ∧ ((x.add y).clamp (Z.pos 0) big).h.val=_
  simp only [R.clamp,T,Bool.cond_true]
  simp only [R.add,hx.good,Y,Bool.and_self,Bool.cond_true]
  unfold y
  constructor
  · simp only [Z.upper,Z.addN,Z.pos]
    congr 1
    rw [nadd,Nat.zero_add,Z.nat_eq,Z.val_sub,Z.val_add,Z.val_neg,hx.low,Z.val_mk,nsub]
    simp only [Z.val_mk]
    omega
  · rw [Z.val_lower,Z.val_add,hx.high,Z.val_pos,low_eq,Nat.cast_min,Nat.cast_zero,add_zero]
    rfl

end OrbitPanel.Speed.PositiveMoment

namespace OrbitPanel.Speed.PositiveMoment
open SPA SPA.Global
set_option maxHeartbeats 150000
set_option maxRecDepth 8192

def Vertex (x : Vec) := ∀ j<64, Valid (x j) (x j).l.nat (x j).h.nat ∧ (x j).l=Z.pos (x j).l.nat

theorem vertex_of {x : Vec} (e : edges x=true) (l : all 64 (fun j => Nat.beq (x j).l.n 0)=true) :
    Vertex x := by
  intro j hj
  obtain ⟨q,_⟩ := Bool.and_eq_true_iff.mp (all_iff.mp e j hj)
  obtain ⟨a,b⟩ := Bool.and_eq_true_iff.mp q
  refine ⟨signed a b,?_⟩
  have t := Nat.eq_of_beq_eq_true (all_iff.mp l j hj)
  rw [Z.nat,t,show Nat.sub (x j).l.p 0=(x j).l.p by rfl]
  exact (by rw [Z.pos,← t])

def stable (s : Seg) : Bool :=
  Nat.beq s.l s.u || (Nat.ble 1 s.den && s.c.good && s.c.l.ge0)

def stableAll (t : Tables) : Bool := all 256 fun i => stable (t.seg i)

structure Interpolated (x : R) (w : Bounds) : Prop where
  l : x.l=Z.pos w.l
  h : x.h.val=w.h

theorem Interpolated.ok {x : R} {w : Bounds} (h : Interpolated x w) (g : Nat.ble w.l w.h=true) :
    Valid x w.l w.h := by
  exact ⟨by rw [h.l,Z.val_pos],h.h,Nat.ble_eq.mp g⟩

theorem interpolation {t : Tables} (ht : t.Exact) (stableT : stableAll t=true)
    {x : Vec} (hx : Vertex x) {j : ℕ} (hj : j<256) :
    Interpolated (interp x (t.seg j)) (interpPos x (t.seg j)) := by
  have stableJ := all_iff.mp stableT j hj
  obtain ⟨l,u,p⟩ := (ht.segs j hj).1
  obtain ⟨xl,el⟩ := hx _ l
  obtain ⟨xu,_⟩ := hx _ u
  obtain ⟨xp,_⟩ := hx _ p
  let s := t.seg j
  by_cases same : s.l=s.u
  · have one : Nat.beq (t.seg j).l (t.seg j).u=true := Nat.beq_eq.mpr same
    simp only [interp,interpPos,one,Bool.cond_true]
    exact ⟨el,xl.high⟩
  · have one : Nat.beq (t.seg j).l (t.seg j).u=false :=
      Bool.eq_false_iff.mpr (fun h => same (Nat.beq_eq.mp h))
    simp only [stable,one,Bool.false_or,Bool.and_eq_true,Nat.ble_eq] at stableJ
    obtain ⟨⟨den,good⟩,pos⟩ := stableJ
    have hc := signed good pos
    have sum := ((xl.scale s.a).add (xu.scale s.b)).over den
    have err := hc.multiply xp.top
    have goodErr := (positive (below_mul hc.ord xp.top.ord)).good
    simp only [interp,interpPos,one,Bool.cond_false,err,goodErr,Bool.cond_true]
    exact ⟨(sum.leftShift _).1,(sum.leftShift _).2⟩

end OrbitPanel.Speed.PositiveMoment

namespace OrbitPanel.Speed.PositiveMoment
open SPA SPA.Global
set_option maxHeartbeats 150000
set_option maxRecDepth 8192

theorem addPositive {a b c d : ℕ} (h : a≤b) (l : c≤d) :
    (R.positive a b).add (R.positive c d)=R.positive (Nat.add a c) (Nat.add b d) := by
  simp only [R.add,(positive h).good,(positive l).good,Bool.and_self,Bool.cond_true]
  rfl

def Summary.add (s : Summary) (i : ℕ) (w : Bounds) : Summary :=
  let total := Nat.add s.l w.l
  let yes := s.pass && Nat.ble w.l w.h
  bif Nat.ble 1 i then
    ⟨yes,total,Nat.add s.x (lowMul w.h w.h),Nat.add s.y (highMul w.h w.h)⟩
  else ⟨yes,total,s.x,s.y⟩

def addData (m : Moment) (i : ℕ) (v : R) : Moment :=
  ⟨m.pass && v.good && v.l.ge0,m.lo.add v.bottom,
      bif Nat.ble 1 i then m.pow.add (v.top.pow 2) else m.pow⟩

theorem advance {i : ℕ} {s : Summary} {v : R} {w : Bounds}
    (hs : s.pass=true) (hp : s.x ≤ s.y) (e : Interpolated v w) (g : Nat.ble w.l w.h=true) :
    addData s.toMoment i v = (s.add i w).toMoment ∧ (s.add i w).x≤(s.add i w).y := by
  let b := e.ok g
  have E := below_mul b.top.ord b.top.ord
  simp only [addData,Summary.toMoment,Summary.add,b.good,b.nn,b.lowOnly e.l,b.top.sqr,
    hs,g,addPositive le_rfl le_rfl,addPositive hp E,Bool.and_self]
  cases h : Nat.ble 1 i <;> simp only [Bool.cond_true,Bool.cond_false]
  · exact ⟨True.intro,hp⟩
  · exact ⟨True.intro,Nat.add_le_add hp E⟩

theorem moments_exact {t : Tables} (ht : t.Exact) (stableT : stableAll t=true)
    {x : Vec} (hx : Vertex x) {n : ℕ} (hn : n≤256) (ok : (stats t x n).pass=true) :
    moments t x 2 n=(stats t x n).toMoment ∧ (stats t x n).x≤(stats t x n).y := by
  induction n with
  | zero => exact ⟨rfl,le_rfl⟩
  | succ n ih =>
    let w := interpPos x (t.seg n)
    let s := stats t x n
    change (s.add n w).pass=true at ok
    have old : s.pass=true ∧ Nat.ble w.l w.h=true := by
      unfold Summary.add at ok
      cases h : Nat.ble 1 n <;> simp only [h,Bool.cond_true,Bool.cond_false,Bool.and_eq_true] at ok <;>
        exact ok
    obtain ⟨E,H⟩ := ih (by omega) old.1
    change addData (moments t x 2 n) n (interp x (t.seg n)) = (s.add n w).toMoment ∧
      (s.add n w).x≤(s.add n w).y
    rw [E]
    exact advance old.1 H (interpolation ht stableT hx hn) old.2

theorem square_eq {x : Vec} (hx : Vertex x) : square x=powers x 2 := by
  funext i
  simp only [square,Bool.cond_eq_ite,Nat.ble_eq]
  split
  · rfl
  · exact (hx i (by omega)).1.sqr.symm

end OrbitPanel.Speed.PositiveMoment

namespace OrbitPanel.Speed.PositiveMoment
open SPA SPA.Global
set_option maxHeartbeats 150000
set_option maxRecDepth 8192

theorem equivalent {t : Tables} (ht : t.Exact) (stableT : stableAll t=true)
    {x : Vec} {i : ℕ} (h : (preparePos t x i).1=true) :
    preparePos t x i=prepare t x 3 i := by
  let mom := (stats t x 256).toMoment
  let cap := caps 3
  let a := rate 3 i
  let tail := leftOver x cap mom 2
  let f := factor a mom tail
  let inv := inverse x 2 a f
  change (edges x && all 64 (fun j => Nat.beq (x j).l.n 0) && mom.pass &&
      tail.good && tail.h.ge0 && f.below (R.one.scale 5) && inv.below cap && allGood (square x))=true at h
  simp only [Bool.and_eq_true] at h
  have E := h.1.1.1.1.1
  have input := vertex_of E.1.1 E.1.2
  have eq := (moments_exact ht stableT input le_rfl E.2).1
  simp only [preparePos,prepare,square_eq input,show Nat.sub 3 1=2 by rfl,eq,E.1.2,Bool.and_true]

end OrbitPanel.Speed.PositiveMoment

namespace OrbitPanel.Speed.PositiveMoment
open SPA SPA.Global
set_option maxHeartbeats 150000
set_option maxRecDepth 8192

def step (u : Params) (a : Model) (i : ℕ) (x y : Vec) : Bool :=
  let v := preparePos a.tables x i
  fast u a.digits a.matrices v.1 v.2 y

private theorem input_good {u : Params} {e : Digits} {m : Matrices}
    {p : Bool} {v : Input} {y : Vec} (h : fast u e m p v y=true) : p=true := by
  simp only [fast,checkedParts,Bool.and_eq_true] at h
  exact h.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1

theorem to_signed {u : Params} {a : Model} (hu : u.Exact a.matrices)
    (ht : a.tables.Exact) (stableT : stableAll a.tables=true)
    {i : ℕ} {x y : Vec} (h : step u a i x y=true) : a.check 3 i x y=true := by
  let v := preparePos a.tables x i
  have H := input_good (u:=u) (e:=a.digits) (m:=a.matrices) (p:=v.1) (v:=v.2) (y:=y) h
  have E := equivalent ht stableT H
  apply correct hu
  rw [step,E] at h
  exact h


end OrbitPanel.Speed.PositiveMoment
