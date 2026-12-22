module
public import TrackOrbitPanel.QuickProjection
import all TrackOrbitPanel.QuickProjection
@[expose] public section


/-! Equivalence of the pointwise damping including both narrow and wide intervals. Checks for the cached projection bounds and upper error coefficients. -/
namespace OrbitPanel.Speed
open SPA SPA.Global
set_option maxHeartbeats 600000
set_option maxRecDepth 8192
set_option Elab.async false

structure N.Matches (n : N) (d : Node) : Prop where
  center : d.center.val=n.c
  linear : d.linear.val=n.l
  density : d.density.val= -(n.d:ℤ)
  error : d.error.val=n.e
  top : d.top.val=n.h

theorem addU {x y : Z} {a b : ℕ} (h : x.val=a) (g : y.val=b) :
    (x.add y).val=Nat.add a b := by rw [Z.val_add,h,g,nadd,Nat.cast_add]
theorem mulU {x y : Z} {a b : ℕ} (h : x.val=a) (g : y.val=b) :
    (x.up y).val=mu a b := by rw [Z.up_eq,h,g,cast_mu]
theorem ceilU {x : Z} {a : ℕ} (h : x.val=a) (b : ℕ) :
    (x.ceil b).val=up a b := by rw [Z.val_ceil,h,cast_up]
theorem lowU {x y : Z} {a b : ℕ} (h : x.val=a) (g : y.val=b) :
    (x.lower y).val=low a b := by rw [Z.val_lower,h,g,low_eq,Nat.cast_min]

theorem den_center {p : P} {v : R} {i : ℕ} (h : p.Hit v i) (hp : p.hi i=0)
    {z : Z} {n : ℕ} (e : z.val=n) :
    (v.times z).center.val= -(up (Nat.add (mu (p.nlo i) n) (md (p.nhi i) n)) 1:ℤ) ∧
    (v.times z).h.val= -(md (p.nhi i) n:ℤ) := by
  obtain ⟨hl,hu⟩ := h.nonpos hp
  have l : (v.times z).l.val= -(mu (p.nlo i) n:ℤ) := by
    rw [R.times,Z.val_floor,Z.val_mul,hl,e,cast_mu,upProduct,neg_mul,ceilShift,neg_neg]
    rfl
  have r : (v.times z).h.val= -(md (p.nhi i) n:ℤ) := by
    rw [R.times,Z.val_ceil,Z.val_mul,hu,e,cast_md,neg_mul,ceilShift,neg_neg]
    rfl
  exact ⟨neg_center l r,r⟩

def narrow (x : P) (i q dq other mag radius l h top : ℕ) : N :=
  let p := Nat.shiftRight (Nat.add l h) 1
  let mixed := Nat.add (mu q other) (mu dq mag)
  let rem := up (mu top (mu radius radius)) 1
  let dh := md (x.nhi i) p
  let den := up (Nat.add (mu (x.nlo i) p) dh) 1
  let err := Nat.add (Nat.add (Nat.add (mu (Nat.sub h p) (Nat.add G radius)) rem)
    (mu p mixed)) (mu dq (Nat.sub den dh))
  ⟨p,p,den,err,top,Nat.ble l h && Nat.ble dh den⟩

def regular (x : R) (q dq other mag radius : Z) (value : R) (top : Z) : Node :=
  let p := value.center
  let mixed := (q.up other).add (dq.up mag)
  let rem := (top.up (radius.up radius)).ceil 1
  let den := x.times p
  let err := (((value.rad.up ((Z.pos G).add radius)).add rem).add (p.up mixed)).add
    (dq.up den.rad)
  ⟨p,p,den.center,err,top⟩

theorem regular_eq {x : P} {v : R} {i : ℕ} (hit : x.Hit v i) (hi : x.hi i=0)
    {q dq other mag radius top : Z} {Q D O M A T l h : ℕ}
    (eq : q.val=Q) (ed : dq.val=D) (eo : other.val=O) (em : mag.val=M)
    (er : radius.val=A) (et : top.val=T)
    (ok : (narrow x i Q D O M A l h T).ok=true) :
    (narrow x i Q D O M A l h T).Matches
      (regular v q dq other mag radius (R.positive l h) top) := by
  let p := Nat.shiftRight (Nat.add l h) 1
  let dh := md (x.nhi i) p
  let den := up (Nat.add (mu (x.nlo i) p) dh) 1
  let value := R.positive l h
  change (Nat.ble l h && Nat.ble dh den)=true at ok
  have side := mid_le (Bool.and_eq_true_iff.mp ok).1
  have dr := Nat.ble_eq.mp (Bool.and_eq_true_iff.mp ok).2
  have center : value.center.val=p := pos_center _ _
  have radial : value.rad.val=Nat.sub h p := by
    rw [R.rad,Z.val_sub,center,nsub,Int.ofNat_sub side]
    rfl
  obtain ⟨dc,dd⟩ := den_center hit hi center
  have correction : (v.times value.center).rad.val=Nat.sub den dh := by
    rw [R.rad,Z.val_sub,dc,dd,nsub,Int.ofNat_sub dr]
    exact (by omega : -(dh:ℤ) - -(den:ℤ) = ↑den - ↑dh)
  exact ⟨center,center,dc,addU (addU (addU (mulU radial (addU (Z.val_pos _) er))
    (ceilU (mulU et (mulU er er)) _)) (mulU center (addU (mulU eq eo) (mulU ed em))))
      (mulU ed correction),et⟩

def broad (l h bottom top : ℕ) : N :=
  let p := Nat.shiftRight (Nat.add l h) 1
  ⟨p,0,0,high (Nat.sub p bottom) (Nat.sub top p),top,Nat.ble p top || Nat.ble bottom p⟩

def fallback (value total : R) : Node :=
  let p := value.center
  ⟨p,Z.pos 0,Z.pos 0,(p.sub total.l).upper (total.h.sub p),total.h⟩

theorem fallback_eq {l h bottom top : ℕ} (ok : (broad l h bottom top).ok=true) :
    (broad l h bottom top).Matches (fallback (R.positive l h) (R.positive bottom top)) := by
  let p := Nat.shiftRight (Nat.add l h) 1
  change (Nat.ble p top || Nat.ble bottom p)=true at ok
  have side := Bool.or_eq_true_iff.mp ok
  simp only [Nat.ble_eq] at side
  refine ⟨pos_center _ _,by simp [fallback,broad],by simp [fallback,broad],?_,Z.val_pos _⟩
  change (((R.positive l h).center.sub (Z.pos bottom)).upper
    ((Z.pos top).sub (R.positive l h).center)).val=high (Nat.sub p bottom) (Nat.sub top p)
  rw [Z.val_upper,Z.val_sub,Z.val_sub,Z.val_pos,Z.val_pos,pos_center,high_eq,nsub,nsub,Nat.cast_max]
  omega

theorem evaluate_eq (e : Digits) {x : P} {v : R} {i : ℕ} (hit : x.Hit v i)
    {q dq head other : Z} {Q D H O : ℕ}
    (eq : q.val=Q) (ed : dq.val=D) (eh : head.val=H) (eo : other.val=O) (pq : 0<Q)
    (ok : (evaluate e x i H O Q D).ok=true) :
    (evaluate e x i H O Q D).Matches (evalNode e v head other q dq) := by
  let M := Nat.add H O
  let m := head.add other
  let A := Nat.add (mu Q M) (mu D (low 2305843009213693952 (Nat.add (x.mag i) M)))
  let r := (q.up m).add (dq.up (twiceG.lower (v.mag.add m)))
  let a := mu (x.nlo i) Q
  let b := md (x.nhi i) Q
  let l := e.lowAt a
  let h := e.highAt b
  let T := e.highAt (Nat.sub b A)
  let B := e.lowAt (Nat.sub (Nat.add a A) (md (x.lo i) Q))
  let vb := v.times q
  let value := e.damp vb
  let total := e.damp ⟨vb.l.sub r,vb.h.add r⟩
  have em : m.val=M := addU eh eo
  have er : r.val=A := addU (mulU eq em) (mulU ed (lowU (Z.val_pos _) (addU hit.mag em)))
  obtain ⟨xl,xp,xh,xu⟩ := times_pos hit eq
  have vs : value=R.positive l h := by
    change R.positive (e.lowAt (v.times q).l.debt) (e.highAt (v.times q).h.debt)=_
    rw [xl,xh]
  have ts : total=R.positive B T := by
    change R.positive (e.lowAt ((v.times q).l.sub r).debt)
      (e.highAt ((v.times q).h.add r).debt)=_
    rw [debt_add _ er,debt_sub _ er,xl,xh,xp]
  have branch : vb.h.neg.ge0=Nat.beq (x.hi i) 0 := by
    apply Bool.eq_iff_iff.mpr
    rw [mag_zero,Nat.beq_eq]
    change (v.times q).h.nat=0 ↔ _
    rw [xu,mu_zero pq]
  have test : (r.times 5).lt twiceG=Nat.ble (Nat.mul A 5) 2305843009213693951 := by
    apply Bool.eq_iff_iff.mpr
    rw [Z.lt_true,Z.val_times,er,twiceG,Z.val_pos,Nat.ble_eq,nmul]
    omega
  have E : evaluate e x i H O Q D =
      (bif Nat.beq (x.hi i) 0 && Nat.ble (Nat.mul A 5) 2305843009213693951 then
        narrow x i Q D O M A l h T else broad l h B T) := rfl
  have V : evalNode e v head other q dq =
      (bif vb.h.neg.ge0 && (r.times 5).lt twiceG then
        regular v q dq other m r value total.h else fallback value total) := rfl
  rw [E] at ok ⊢
  rw [V,branch,test,vs,ts]
  cases hchoice : Nat.beq (x.hi i) 0 && Nat.ble (Nat.mul A 5) 2305843009213693951 with
  | false =>
    rw [hchoice] at ok
    exact fallback_eq ok
  | true =>
    rw [hchoice] at ok
    exact regular_eq hit (Nat.eq_of_beq_eq_true (Bool.and_eq_true_iff.mp hchoice).1) eq ed eo em er
      (Z.val_pos T) ok

def natMatch (z : Z) (n : ℕ) := Nat.beq z.p (Nat.add z.n n)
theorem natMatch_val {z : Z} {n : ℕ} (h : natMatch z n=true) : z.val=n := by
  rw [natMatch,Nat.beq_eq,nadd] at h
  rw [Z.val]
  omega

def Tune.test (u : Tune) (m : PM) (n : ℕ) :=
  Nat.beq u.width m.width && natMatch m.err u.err &&
    all n (fun i => Nat.beq (m.s i).p 0)

theorem Tune.checked {u : Tune} {m : PM} {n : ℕ} (h : u.test m n=true) :
    u.Exact m n := by
  simp only [test,Bool.and_eq_true,Nat.beq_eq,all_iff] at h
  refine ⟨h.1.1,natMatch_val h.1.2,?_⟩
  intro i hi
  rw [Z.val,h.2 i hi]
  simp

structure Params.Exact (u : Params) (m : Matrices) : Prop where
  a : u.a.Exact m.coeff 64
  b : u.b.Exact m.absCoeff 64
  c : u.c.Exact m.curvature 64
  w : u.w.Exact m.weights 1235
  x : u.x.Exact m.absWeights 1235
  j : u.j.Exact m.products 1235
  tail : ∀ i<1235,(m.tail i).val=lane 160 u.tail i
  high : ∀ i<19,∀ r<64,(m.plus i r).grid.l.debt=lane 160 u.minus (Nat.add (Nat.mul i 64) r) ∧
    (m.plus i r).grid.h.nat=lane 160 u.plus (Nat.add (Nat.mul i 64) r)
  remn : ∀ r<64,(m.remn r).ge0=true

def Params.test (u : Params) (m : Matrices) :=
  u.a.test m.coeff 64 && u.b.test m.absCoeff 64 && u.c.test m.curvature 64 &&
  u.w.test m.weights 1235 && u.x.test m.absWeights 1235 && u.j.test m.products 1235 &&
  all 1235 (fun i => natMatch (m.tail i) (lane 160 u.tail i)) &&
  all 19 (fun i => all 64 fun r =>
    let g := (m.plus i r).grid
    let j := Nat.add (Nat.mul i 64) r
    Nat.beq g.l.debt (lane 160 u.minus j) && Nat.beq g.h.nat (lane 160 u.plus j)) &&
  all 64 (fun r => (m.remn r).ge0)

theorem Params.checked {u : Params} {m : Matrices} (h : u.test m=true) :
    u.Exact m := by
  simp only [test,Bool.and_eq_true,Nat.beq_eq,all_iff] at h
  obtain ⟨⟨⟨⟨⟨⟨⟨⟨ha,hb⟩,hc⟩,hw⟩,hx⟩,hj⟩,ht⟩,hh⟩,hr⟩ := h
  exact ⟨Tune.checked ha,Tune.checked hb,Tune.checked hc,Tune.checked hw,Tune.checked hx,
    Tune.checked hj,fun i hi => natMatch_val (ht i hi),hh,hr⟩

structure Prepared (v : Input) : Prop where
  q : 0<v.q.nat
  dq : v.dq.ge0=true
  tail : v.tail.ge0=true
  signs : ∀ i<64,(v.center i).ge0=true ∧ (v.radii i).ge0=true ∧ (v.top i).ge0=true

theorem Prepared.radius {v : Input} (h : Prepared v) {i : ℕ} (hi : i<64) :
    (v.radii i).val=(v.radii i).nat := nn_val (h.signs i hi).2.1

theorem Prepared.rate {v : Input} (h : Prepared v) : v.q.val=v.q.nat := by
  have t := h.q
  rw [Z.nat_eq] at t ⊢
  omega

structure F.Agrees (f : F) (z : Front) : Prop where
  a : f.a.Agrees z.x
  b : f.b.Agrees z.head
  c : f.c.Agrees z.curve
  r : f.r.Agrees z.rest

theorem front_agrees {u : Params} {m : Matrices} {v : Input} (hu : u.Exact m) (hv : Prepared v) :
    (prepareF u m v).Agrees (front m v) := by
  refine ⟨agrees hu.a ?_,agrees hu.b ?_,agrees hu.c ?_,agrees hu.b ?_⟩
  · intro i hi
    exact nn_val (hv.signs i hi).1
  · intro i hi
    apply nn_val
    simp only [Input.head,Bool.cond_eq_ite]
    split
    · exact (hv.signs i hi).2.1
    · rfl
  · intro i hi
    exact nn_val (hv.signs i hi).2.2
  · intro i hi
    apply nn_val
    simp only [Input.rest,Bool.cond_eq_ite]
    split
    · rfl
    · exact (hv.signs i hi).2.1

theorem F.Agrees.pass {f : F} {z : Front} (h : f.Agrees z)
    (a : f.a.pass=true) (b : f.b.pass=true) (c : f.c.pass=true) (r : f.r.pass=true) :
    z.pass=true := by
  simp only [Front.pass,← h.a.1,← h.b.1,← h.c.1,← h.r.1,a,b,c,r,Bool.and_self]

def Nodes (d : ℕ → N) (z : ℕ → Node) := ∀ i<1235,(d i).Matches (z i)

theorem nodes_eq {u : Params} {m : Matrices} {v : Input} {e : Digits} {f : F} {z : Front}
    (hu : u.Exact m) (hv : Prepared v) (hf : f.Agrees z)
    (ok : all 1235 (fun j => (node u e v f j).ok)=true) :
    Nodes (node u e v f) (damp e m v z) := by
  intro i hi
  refine evaluate_eq e (hf.a.2 i) hv.rate (nn_val hv.dq) ?_ ?_ hv.q (all_iff.mp ok i hi)
  · have one : (z.head.point i).h.nat=f.b.hi i := (hf.b.2 i).hi
    rw [Z.val_upper,Z.val_pos,← one,Z.nat_eq]
    omega
  · have c : (z.curve.point i).h.val=(f.c.hi i:ℤ)-f.c.nhi i := (hf.c.2 i).hval
    have r : (z.rest.point i).h.val=(f.r.hi i:ℤ)-f.r.nhi i := (hf.r.2 i).hval
    rw [Z.val_upper,Z.val_pos,Z.val_add,Z.val_add,c,r,mulU (hu.tail i hi) (nn_val hv.tail)]
    simp only [nsub,nadd]
    omega

end OrbitPanel.Speed
