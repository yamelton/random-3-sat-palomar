module
public import TrackOrbitPanel.Group
import all TrackOrbitPanel.Group
public import TrackOrbitPanel.Rows
import all TrackOrbitPanel.Rows
@[expose] public section


/-! The image computation in nonnegative integers. The packed projections use a known sign for each vector. All signed floor and ceiling operations retain the exact original grid convention. -/
namespace OrbitPanel.Speed
open SPA SPA.Global
set_option maxHeartbeats 600000
set_option maxRecDepth 8192
set_option Elab.async false

structure Tune where
  width : ℕ
  err : ℕ
  deriving Inhabited
structure Params where
  a : Tune
  b : Tune
  c : Tune
  w : Tune
  x : Tune
  j : Tune
  minus : ℕ
  plus : ℕ
  tail : ℕ
  deriving Inhabited

structure S where
  p : ℕ
  b : ℕ
  total : ℕ
  max : ℕ

structure P where
  p : ℕ
  b : ℕ
  e : ℕ
  pass : Bool

def accum (m : PM) (x : ℕ → ℕ) (n : ℕ) : S :=
  iter n ⟨0,0,0,0⟩ fun i t =>
    let v := x i
    ⟨Nat.add t.p (Nat.mul (m.p i) v),Nat.add t.b (Nat.mul (m.s i).n v),
    Nat.add t.total v,high t.max v⟩

def pm (u : Tune) (m : PM) (x : ℕ → ℕ) (n : ℕ) : P :=
  let t := accum m x n
  ⟨t.p,t.b,Nat.mul t.total u.err,Nat.ble (Nat.mul t.max u.width) (mask 192)⟩

def P.laneAt (p : P) (i : ℕ) := lane 192 p.p i
def P.hi (p : P) (i : ℕ) := up (Nat.sub (Nat.add (p.laneAt i) p.e) p.b) 60
def P.nlo (p : P) (i : ℕ) := up (Nat.sub (Nat.add p.b p.e) (p.laneAt i)) 60
def P.mag (p : P) (i : ℕ) := high (p.nlo i) (p.hi i)
def P.nhi (p : P) (i : ℕ) := Nat.shiftRight (Nat.sub p.b (Nat.add (p.laneAt i) p.e)) 60
def P.lo (p : P) (i : ℕ) := Nat.shiftRight (Nat.sub (p.laneAt i) (Nat.add p.b p.e)) 60

structure N where
  c : ℕ
  l : ℕ
  d : ℕ
  e : ℕ
  h : ℕ
  ok : Bool
  deriving Inhabited

def evaluate (e : Digits) (x : P) (i head other q dq : ℕ) : N :=
  let mag := Nat.add head other
  let a := mu (x.nlo i) q
  let b := md (x.nhi i) q
  let radius := Nat.add (mu q mag) (mu dq (low 2305843009213693952 (Nat.add (x.mag i) mag)))
  let top := e.highAt (Nat.sub b radius)
  let l := e.lowAt a
  let h := e.highAt b
  let p := Nat.shiftRight (Nat.add l h) 1
  bif Nat.beq (x.hi i) 0 && Nat.ble (Nat.mul radius 5) 2305843009213693951 then
    let mixed := Nat.add (mu q other) (mu dq mag)
    let rem := up (mu top (mu radius radius)) 1
    let dh := md (x.nhi i) p
    let den := up (Nat.add (mu (x.nlo i) p) dh) 1
    let err := Nat.add (Nat.add (Nat.add (mu (Nat.sub h p) (Nat.add G radius)) rem)
      (mu p mixed)) (mu dq (Nat.sub den dh))
    ⟨p,p,den,err,top,Nat.ble l h && Nat.ble dh den⟩
  else
    let bottom := e.lowAt (Nat.sub (Nat.add a radius) (md (x.lo i) q))
    ⟨p,0,0,high (Nat.sub p bottom) (Nat.sub top p),top,Nat.ble p top || Nat.ble bottom p⟩

structure F where
  a : P
  b : P
  c : P
  r : P

def prepareF (u : Params) (m : Matrices) (v : Input) : F :=
  ⟨pm u.a m.coeff (fun i => (v.center i).nat) 64,
   pm u.b m.absCoeff (fun i => (v.head i).nat) 64,
   pm u.c m.curvature (fun i => (v.top i).nat) 64,
   pm u.b m.absCoeff (fun i => (v.rest i).nat) 64⟩

def node (u : Params) (e : Digits) (v : Input) (f : F) (i : ℕ) : N :=
  let other := Nat.sub (Nat.add (Nat.add (f.c.hi i) (f.r.hi i))
    (mu (lane 160 u.tail i) v.tail.nat)) (Nat.add (f.c.nhi i) (f.r.nhi i))
  evaluate e f.a i (f.b.hi i) other v.q.nat v.dq.nat

structure U where
  y : P
  d : P
  e : P
  j : P

def prepareU (u : Params) (m : Matrices) (d : ℕ → N) : U :=
  ⟨pm u.w m.weights (fun i => (d i).c) 1235,
    pm u.w m.weights (fun i => (d i).d) 1235,
    pm u.x m.absWeights (fun i => (d i).e) 1235,
    pm u.j m.products (fun i => (d i).l) 1235⟩

def head (w : U) (v : Input) (r : ℕ) :=
  iter 24 0 fun i a => Nat.add a (mu (w.j.mag (Nat.add (Nat.mul r 24) i)) (v.radii i).nat)

def band (d : ℕ → N) (r p : ℕ) :=
  iter 19 0 fun i a => Nat.add a
    (mu (lane 160 p (Nat.add (Nat.mul i 64) r)) (d (Nat.mul i 65)).h)

def row (u : Params) (m : Matrices) (v : Input) (d : ℕ → N) (w : U) (r : ℕ) : R :=
  let e := Nat.add (Nat.add (Nat.add (Nat.add (w.e.hi r) (mu v.q.nat (head w v r)))
    (mu v.dq.nat (w.d.mag r))) (up (d 1170).h 7)) (m.remn r).nat
  let l := Nat.sub (Nat.add 576460752303423488 (w.y.lo r))
    (Nat.add (Nat.add e (w.y.nlo r)) (band d r u.minus))
  let h : Z := ⟨Nat.add (Nat.add (Nat.add 576460752303423488 (w.y.hi r))
      e) (band d r u.plus), w.y.nhi r⟩
  (⟨Z.pos l,(Z.pos G).lower h⟩ : R).fine

theorem decompose (z : Z) : z.val=(z.nat:ℤ)-z.debt := by
  rw [Z.nat_eq,Z.debt_eq]
  omega

theorem pos_val {z : Z} {u : ℕ} (h : z.val=u) : z.nat=u ∧ z.debt=0 := by
  rw [Z.nat_eq,Z.debt_eq]
  omega

theorem neg_val {z : Z} {u : ℕ} (h : z.val= -(u:ℤ)) : z.nat=0 ∧ z.debt=u := by
  rw [Z.nat_eq,Z.debt_eq]
  omega

theorem nn_val {z : Z} (h : z.ge0=true) : z.val=z.nat := by
  rw [Z.ge0_true] at h
  rw [Z.nat_eq]
  omega

theorem pos_floor (z : Z) (b : ℕ) :
    (z.floor b).nat=Nat.shiftRight z.nat b ∧ (z.floor b).debt=up z.debt b := by
  by_cases h : 0≤z.val
  · have d : z.debt=0 := by rw [Z.debt_eq]; omega
    rw [d,up_zero]
    have e : (z.floor b).val=Nat.shiftRight z.nat b := by rw [Z.floor,Z.val_mk,d,up_zero]; simp
    exact pos_val e
  · have d : z.nat=0 := by rw [Z.nat_eq]; omega
    rw [d,show Nat.shiftRight 0 b=0 by simp]
    have e : (z.floor b).val= -(up z.debt b:ℤ) := by rw [Z.floor,Z.val_mk,d]; simp
    exact neg_val e

theorem pos_ceil (z : Z) (b : ℕ) :
    (z.ceil b).nat=up z.nat b ∧ (z.ceil b).debt=Nat.shiftRight z.debt b := by
  exact ⟨(pos_floor z.neg b).2,(pos_floor z.neg b).1⟩

theorem by_nat (z : Z) {w : Z} {n : ℕ} (h : w.val=n) :
    (z.mul w).nat=Nat.mul z.nat n ∧ (z.mul w).debt=Nat.mul z.debt n := by
  have H (a : ℤ) : (a*(n:ℤ)).toNat=Nat.mul a.toNat n := by
    change _ = a.toNat*n
    by_cases h : 0≤a
    · exact_mod_cast (show ((((a*n).toNat : ℤ))) = ((a.toNat:ℤ)*n) by
        rw [Int.toNat_of_nonneg (by positivity),Int.toNat_of_nonneg h])
    · have h' := mul_nonpos_of_nonpos_of_nonneg (le_of_not_ge h) (Int.natCast_nonneg n)
      rw [show (a*n).toNat=0 by omega,show a.toNat=0 by omega,Nat.zero_mul]
  rw [Z.nat_eq,Z.debt_eq,Z.nat_eq,Z.debt_eq,Z.val_mul,h,← neg_mul,H,H]
  exact ⟨rfl,rfl⟩

structure Tune.Exact (u : Tune) (m : PM) (n : ℕ) : Prop where
  width : u.width=m.width
  err : m.err.val=u.err
  shift : ∀ i<n,(m.s i).val = -((m.s i).n:ℤ)

def S.written (a : S) (neg : Bool) : PackedSums :=
  bif neg then ⟨0,a.p,a.b,a.total,a.max⟩ else ⟨a.p,0,-(a.b:ℤ),a.total,a.max⟩

def Direction (negative : Bool) (x : ℕ → ℕ) (z : ℕ → Z) (n : ℕ) :=
  ∀ i<n,(z i).val=(bif negative then -((x i):ℤ) else (x i:ℤ))

theorem accum_exact {u : Tune} {m : PM} {k : ℕ} (ht : u.Exact m k)
    {negative : Bool} {x : ℕ → ℕ} {z : ℕ → Z} (h : Direction negative x z k) {n : ℕ} (hn : n≤k) :
    (m.accum z n).read=(accum m x n).written negative := by
  induction n with
  | zero => cases negative <;> simp [PM.accum,accum,Sums.read,S.written,iter_zero]
  | succ n ih =>
    have old := ih (by omega)
    have h₁ := congrArg PackedSums.positive old
    have h₂ := congrArg PackedSums.negative old
    have h₃ := congrArg PackedSums.bias old
    have h₄ := congrArg PackedSums.total old
    have h₅ := congrArg PackedSums.biggest old
    have v := h n hn
    let a := m.accum z n
    let b := accum m x n
    change Sums.read ⟨Nat.add a.p (Nat.mul (m.p n) (z n).nat),
      Nat.add a.n (Nat.mul (m.p n) (z n).debt),a.bias.add ((z n).mul (m.s n)),
      Nat.add a.total (z n).mag,high a.biggest (z n).mag⟩ =
      S.written ⟨Nat.add b.p (Nat.mul (m.p n) (x n)),Nat.add b.b (Nat.mul (m.s n).n (x n)),
      Nat.add b.total (x n),high b.max (x n)⟩ negative
    cases negative <;> simp only [Bool.cond_true,Bool.cond_false] at v
    · obtain ⟨q,r⟩ := pos_val v
      simp only [Sums.read,S.written,Bool.cond_false] at h₁ h₂ h₃ h₄ h₅
      simp only [a,b,Sums.read,S.written,Z.val_add,Z.val_mul,
        h₁,h₂,h₃,h₄,h₅,v,q,r,ht.shift n hn,Z.mag,Nat.add_zero,Nat.mul_zero]
      simp [mul_comm,add_comm]
    · obtain ⟨q,r⟩ := neg_val v
      simp only [Sums.read,S.written,Bool.cond_true] at h₁ h₂ h₃ h₄ h₅
      simp only [a,b,Sums.read,S.written,Z.val_add,Z.val_mul,
        h₁,h₂,h₃,h₄,h₅,v,q,r,ht.shift n hn,Z.mag,Nat.zero_add,Nat.mul_zero]
      simp [mul_comm,add_comm]

theorem nadd (a b : ℕ) : Nat.add a b = a+b := rfl
theorem nmul (a b : ℕ) : Nat.mul a b = a*b := rfl
theorem nsub (a b : ℕ) : Nat.sub a b = a-b := rfl

def P.view (p : P) (i : ℕ) : R :=
  ⟨Z.floor ⟨p.laneAt i,Nat.add p.b p.e⟩ 60,Z.ceil ⟨Nat.add (p.laneAt i) p.e,p.b⟩ 60⟩

structure P.Hit (p : P) (v : R) (i : ℕ) : Prop where
  l : v.l.val=(p.view i).l.val
  h : v.h.val=(p.view i).h.val

def P.Agrees (p : P) (q : Projection) (negative : Bool := false) : Prop :=
  p.pass=q.pass ∧ ∀ i,p.Hit (bif negative then (q.point i).neg else q.point i) i

private theorem lane_none (b i : ℕ) : lane b 0 i=0 := by simp [lane_eq]

theorem agrees {u : Tune} {m : PM} {k : ℕ} (ht : u.Exact m k)
    {negative : Bool} {x : ℕ → ℕ} {z : ℕ → Z} (h : Direction negative x z k) :
    (pm u m x k).Agrees (m.project z k) negative := by
  have old := accum_exact ht h le_rfl
  have h₁ := congrArg PackedSums.positive old
  have h₂ := congrArg PackedSums.negative old
  have h₃ := congrArg PackedSums.bias old
  have h₄ := congrArg PackedSums.total old
  have h₅ := congrArg PackedSums.biggest old
  cases negative <;>
    simp only [Sums.read,S.written,Bool.cond_false,Bool.cond_true] at h₁ h₂ h₃ h₄ h₅ <;>
    constructor
  · simp only [PM.project,pm,h₅,ht.width]
  · intro j
    constructor <;> simp only [PM.project,pm,Bool.cond_false, Z.val_floor,Z.val_ceil,
      P.view,P.laneAt,Z.val_add,Z.val_sub,Z.val_times,Z.val_mk,h₁,h₂,h₃,h₄,ht.err,lane_none,
      nadd,nmul,Nat.cast_zero,Nat.cast_add,Nat.cast_mul] <;> congr 1 <;> ring
  · simp only [PM.project,pm,h₅,ht.width]
  · intro j
    constructor <;> simp only [PM.project,pm,Bool.cond_true,R.neg,Z.val_neg,Z.val_floor,Z.val_ceil,
      P.view,P.laneAt,Z.val_add,Z.val_sub,Z.val_times,Z.val_mk,h₁,h₂,h₃,h₄,ht.err,lane_none,
      nadd,nmul,Nat.cast_zero,Nat.cast_add,Nat.cast_mul,ceilShift,floorShift,neg_neg] <;> first | (congr 1; ring1) | (congr 2; ring1)

namespace P.Hit
variable {p : P} {v : R} {i : ℕ}
theorem lo (h : p.Hit v i) : v.l.nat=p.lo i := by
  rw [Z.nat_eq,h.l,← Z.nat_eq]
  exact (pos_floor _ _).1
theorem nlo (h : p.Hit v i) : v.l.debt=p.nlo i := by
  rw [Z.debt_eq,h.l,← Z.debt_eq]
  exact (pos_floor _ _).2
theorem hi (h : p.Hit v i) : v.h.nat=p.hi i := by
  rw [Z.nat_eq,h.h,← Z.nat_eq]
  exact (pos_ceil _ _).1
theorem nhi (h : p.Hit v i) : v.h.debt=p.nhi i := by
  rw [Z.debt_eq,h.h,← Z.debt_eq]
  exact (pos_ceil _ _).2
theorem lval (h : p.Hit v i) : v.l.val=(p.lo i:ℤ)-p.nlo i := by
  rw [decompose,h.lo,h.nlo]
theorem hval (h : p.Hit v i) : v.h.val=(p.hi i:ℤ)-p.nhi i := by
  rw [decompose,h.hi,h.nhi]
end P.Hit

private theorem mono_round {x y : ℕ} (h : x≤y) (b : ℕ) :
    Nat.shiftRight x b ≤ up y b := by
  change x >>> b ≤ _
  rw [up_eq,Nat.shiftRight_eq_div_pow,Nat.shiftRight_eq_div_pow]
  exact Nat.div_le_div_right (by omega)

theorem P.ordered (p : P) (i : ℕ) : p.lo i≤p.hi i ∧ p.nhi i≤p.nlo i := by
  simp only [P.lo,P.hi,P.nhi,P.nlo,nsub,nadd]
  exact ⟨mono_round (by omega) _,mono_round (by omega) _⟩

theorem P.Hit.mag {p : P} {v : R} {i : ℕ} (h : p.Hit v i) : v.mag.val=p.mag i := by
  rw [R.mag,Z.val_upper,Z.val_neg,P.mag,high_eq,Nat.cast_max,← h.nlo,← h.hi,Z.debt_eq,Z.nat_eq]
  have ord := (p.ordered i).1
  rw [← h.lo,← h.hi,Z.nat_eq,Z.nat_eq] at ord
  omega

theorem P.Hit.magNeg {p : P} {v : R} {i : ℕ} (h : p.Hit v.neg i) : v.mag.val=p.mag i := by
  rw [← h.mag,R.mag,R.mag,R.neg,Z.val_upper,Z.val_neg,Z.val_upper,Z.val_neg,Z.val_neg,
    Z.val_neg,neg_neg,max_comm]

theorem P.Hit.upper {p : P} {v : R} {i : ℕ} (h : p.Hit v i) (hp : p.b=0) :
    v.h.val=p.hi i := by
  have t : p.nhi i=0 := by simp [P.nhi,hp]
  rw [h.hval,t]
  simp

theorem P.Hit.nonpos {p : P} {v : R} {i : ℕ} (h : p.Hit v i) (hp : p.hi i=0) :
    v.l.val= -(p.nlo i:ℤ) ∧ v.h.val= -(p.nhi i:ℤ) := by
  have t := (p.ordered i).1
  rw [h.hval,h.lval]
  omega

theorem P.Hit.magGe0 {p : P} {v : R} {i : ℕ} (h : p.Hit v i) : 0≤v.mag.val := by
  rw [h.mag]
  omega

theorem mag_zero (x : Z) : x.neg.ge0=true ↔ x.nat=0 := by
  rw [Z.ge0_true,Z.val_neg,Z.nat_eq]
  omega

theorem mu_zero {x q : ℕ} (h : 0<q) : mu x q=0 ↔ x=0 := by
  rw [mu,up_eq,Nat.shiftRight_eq_div_pow,Nat.div_eq_zero_iff]
  constructor
  · intro l
    have hh : Nat.mul x q=0 := by omega
    rw [nmul,Nat.mul_eq_zero] at hh
    omega
  · intro l
    simp [l]

theorem times_pos {p : P} {v : R} {i : ℕ} (h : p.Hit v i) {z : Z} {q : ℕ}
    (hq : z.val=q) :
    (v.times z).l.debt=mu (p.nlo i) q ∧ (v.times z).l.nat=md (p.lo i) q ∧
    (v.times z).h.debt=md (p.nhi i) q ∧ (v.times z).h.nat=mu (p.hi i) q := by
  rw [R.times]
  simp only [mu,md,(pos_floor _ _).1,(pos_floor _ _).2,(pos_ceil _ _).1,(pos_ceil _ _).2,
    (by_nat _ hq).1,(by_nat _ hq).2,h.lo,h.hi,h.nhi,h.nlo,and_self]

theorem debt_sub (x : Z) {z : Z} {q : ℕ} (hq : z.val=q) :
    (x.sub z).debt=Nat.sub (Nat.add x.debt q) x.nat := by
  rw [nsub,nadd,Z.debt_eq,Z.debt_eq,Z.nat_eq,Z.val_sub,hq]
  omega

theorem debt_add (x : Z) {z : Z} {q : ℕ} (hq : z.val=q) :
    (x.add z).debt=Nat.sub x.debt q := by
  rw [nsub,Z.debt_eq,Z.debt_eq,Z.val_add,hq]
  omega

theorem pos_center (a b : ℕ) :
    (R.positive a b).center.val = Nat.shiftRight (Nat.add a b) 1 := by
  simp only [R.center,R.positive,Z.val_floor,Z.val_add,Z.val_pos,nadd,Nat.cast_add,floorShift]
  exact (Int.natCast_shiftRight _ _).symm.trans (by simp)

theorem neg_center {v : R} {a b : ℕ} (l : v.l.val= -(a:ℤ)) (u : v.h.val= -(b:ℤ)) :
    v.center.val= -((up (Nat.add a b) 1):ℤ) := by
  rw [R.center,Z.val_floor,Z.val_add,l,u,cast_up,nadd,Nat.cast_add,ceilShift,neg_neg]
  simp [floorShift,add_comm]

theorem two_eq (a b : ℕ) : up a b = (a+(2^b-1)) >>> b := up_eq _ _

theorem mid_le {a b : ℕ} (h : Nat.ble a b=true) :
    Nat.shiftRight (Nat.add a b) 1 ≤ b := by
  rw [Nat.ble_eq] at h
  change (a+b) >>> 1 ≤ b
  rw [Nat.shiftRight_eq_div_pow]
  omega

end OrbitPanel.Speed
