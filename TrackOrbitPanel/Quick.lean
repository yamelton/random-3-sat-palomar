module
public import TrackOrbitPanel.QuickNode
import all TrackOrbitPanel.QuickNode
@[expose] public section


/-! The Jacobian contribution, high modes, final coordinate intervals, and correctness of a whole image. -/
namespace OrbitPanel.Speed
open SPA SPA.Global
set_option maxHeartbeats 600000
set_option maxRecDepth 8192
set_option Elab.async false

structure U.Agrees (w : U) (t : Rear) : Prop where
  y : w.y.Agrees t.y
  d : w.d.Agrees t.density true
  e : w.e.Agrees t.errors
  j : w.j.Agrees t.jac

theorem rear_agrees {u : Params} {m : Matrices} {d : ℕ → N} {z : ℕ → Node}
    (hu : u.Exact m) (hz : Nodes d z) : (prepareU u m d).Agrees (rear m z) :=
  ⟨agrees hu.w (fun i hi => (hz i hi).center),agrees hu.w (fun i hi => (hz i hi).density),
    agrees hu.x (fun i hi => (hz i hi).error),agrees hu.j (fun i hi => (hz i hi).linear)⟩

theorem U.Agrees.pass {w : U} {t : Rear} (h : w.Agrees t)
    (y : w.y.pass=true) (d : w.d.pass=true) (e : w.e.pass=true) (j : w.j.pass=true) :
    t.pass=true := by
  simp only [Rear.pass,← h.y.1,← h.d.1,← h.e.1,← h.j.1,y,d,e,j,Bool.and_self]

def partialHead (w : U) (v : Input) (r n : ℕ) :=
  iter n 0 fun i a => Nat.add a (mu (w.j.mag (Nat.add (Nat.mul r 24) i)) (v.radii i).nat)

theorem heads_exact {w : U} {t : Rear} (hw : w.Agrees t)
    {v : Input} (hv : Prepared v) (r : ℕ) {n : ℕ} (hn : n≤24) :
    (heads t v r n).val=partialHead w v r n := by
  induction n with
  | zero => simp [heads,partialHead,iter_zero]
  | succ n ih =>
    have E := mulU (hw.j.2 (Nat.add (Nat.mul r 24) n)).mag (hv.radius (i:=n) (by omega))
    change ((t.jac.point _).mag.up (v.radii n)).val=_ at E
    unfold heads partialHead at *
    rw [iter_succ,iter_succ,Z.val_add,ih (by omega),E]
    simp only [nadd,Nat.cast_add]

def partialBand (d : ℕ → N) (r p n : ℕ) :=
  iter n 0 fun i a => Nat.add a
    (mu (lane 160 p (Nat.add (Nat.mul i 64) r)) (d (Nat.mul i 65)).h)

theorem band_neg (x : Z) {y : Z} {k : ℕ} (hy : y.val=k) :
    (((Z.pos 0).lower x).down y).val= -(mu x.debt k:ℤ) := by
  have one : ((Z.pos 0).lower x).val= -(x.debt:ℤ) := by
    rw [Z.val_lower,Z.val_pos,Z.debt_eq]
    omega
  rw [Z.down_eq,one,hy,cast_mu,downProduct,upProduct,neg_mul,ceilShift,neg_neg]
  rfl

theorem band_pos (x : Z) {y : Z} {k : ℕ} (hy : y.val=k) :
    (((Z.pos 0).upper x).up y).val=mu x.nat k := by
  refine mulU ?_ hy
  rw [Z.val_upper,Z.val_pos,Z.nat_eq]
  omega

private theorem lower_add {a b : ℕ} {x y : Z} (hx : x.val= -(a:ℤ)) (hy : y.val= -(b:ℤ)) :
    (x.add y).val= -(Nat.add a b:ℤ) := by
  rw [Z.val_add,hx,hy,nadd,Nat.cast_add,neg_add_rev,add_comm]

private theorem extendBand {p g : R} {l h a b t : ℕ} {top : Z}
    (l₀ : p.l.val= -(l:ℤ)) (h₀ : p.h.val=h)
    (ht : top.val=t) (ea : g.l.debt=a) (eb : g.h.nat=b) :
    (p.l.add (((Z.pos 0).lower g.l).down top)).val= -(Nat.add l (mu a t):ℤ) ∧
    (p.h.add (((Z.pos 0).upper g.h).up top)).val=Nat.add h (mu b t) := by
  rw [← ea,← eb]
  exact ⟨lower_add l₀ (band_neg _ ht),addU h₀ (band_pos _ ht)⟩

private theorem runBand {α β γ : Type} (P : α → β → γ → Prop)
    (x : α) (y : β) (z : γ) (f : ℕ → α → α) (g : ℕ → β → β) (w : ℕ → γ → γ) (n : ℕ)
    (init : P x y z) (step : ∀ i<n, ∀ a b c, P a b c → P (f i a) (g i b) (w i c)) :
    P (iter n x f) (iter n y g) (iter n z w) := by
  induction n with
  | zero => exact init
  | succ n ih =>
    rw [iter_succ,iter_succ,iter_succ]
    exact step n (by omega) _ _ _ (ih (fun i hi => step i (by omega)))

theorem bands_exact {u : Params} {m : Matrices} {d : ℕ → N} {z : ℕ → Node}
    (hu : u.Exact m) (hz : Nodes d z) {r : ℕ} (hr : r<64) {n : ℕ} (hn : n≤19) :
    (bands m z r n).l.val= -(partialBand d r u.minus n:ℤ) ∧
    (bands m z r n).h.val=partialBand d r u.plus n := by
  refine runBand (fun (p : R) (l h : ℕ) => p.l.val= -(l:ℤ) ∧ p.h.val=h)
    R.zero 0 0
    (fun i s => ⟨s.l.add (((Z.pos 0).lower (m.plus i r).grid.l).down (z (Nat.mul i 65)).top),
        s.h.add (((Z.pos 0).upper (m.plus i r).grid.h).up (z (Nat.mul i 65)).top)⟩)
    (fun i s => Nat.add s (mu (lane 160 u.minus (Nat.add (Nat.mul i 64) r)) (d (Nat.mul i 65)).h))
    (fun i s => Nat.add s (mu (lane 160 u.plus (Nat.add (Nat.mul i 64) r)) (d (Nat.mul i 65)).h))
    n ?_ ?_
  · simp [R.zero,R.positive]
  intro i hi s a b prev
  obtain ⟨l,h⟩ := hu.high i (by omega) r hr
  exact extendBand prev.1 prev.2 (hz (Nat.mul i 65) (by rw [nmul]; omega)).top l h

def radiusAt (m : Matrices) (v : Input) (d : ℕ → N) (w : U) (r : ℕ) :=
  Nat.add (Nat.add (Nat.add (Nat.add (w.e.hi r) (mu v.q.nat (head w v r)))
    (mu v.dq.nat (w.d.mag r))) (up (d 1170).h 7)) (m.remn r).nat

theorem error_exact {u : Params} {m : Matrices} {v : Input} {d : ℕ → N} {z : ℕ → Node}
    {w : U} {t : Rear} (hu : u.Exact m) (hv : Prepared v) (hz : Nodes d z)
    (hw : w.Agrees t) (he : w.e.b=0) {r : ℕ} (hr : r<64) :
    (errAt m v z t r).val=radiusAt m v d w r :=
  addU (addU (addU (addU ((hw.e.2 r).upper he)
    (mulU hv.rate (heads_exact hw hv r le_rfl)))
      (mulU (nn_val hv.dq) (P.Hit.magNeg (hw.d.2 r))))
        (ceilU (hz 1170 (by decide)).top 7)) (nn_val (hu.remn r hr))

private theorem twoEnds {p : P} {r : ℕ} {y : R} {A : R} {a b E : ℕ} {e : Z}
    (hy : p.Hit y r) (l : A.l.val= -(a:ℤ)) (h : A.h.val=b) (err : e.val=E) :
    let half := Z.pos 576460752303423488
    let x := (Z.pos 0).upper (((half.add y.l).sub e).add A.l)
    let z := (Z.pos G).lower (((half.add y.h).add e).add A.h)
    let x' := Nat.sub (Nat.add 576460752303423488 (p.lo r)) (Nat.add (Nat.add E (p.nlo r)) a)
    let z' : Z := ⟨Nat.add (Nat.add (Nat.add 576460752303423488 (p.hi r)) E) b,p.nhi r⟩
    (⟨x,z⟩ : R).fine.asI=(⟨Z.pos x',(Z.pos G).lower z'⟩ : R).fine.asI := by
  simp only [R.fine_eq,R.asG_mk,Z.val_upper,Z.val_lower,Z.val_add,Z.val_sub,hy.lval,hy.hval,
    l,h,err,Z.val_pos,Z.val_mk,nadd,nsub]
  have loweq : max (0:ℤ) (576460752303423488 + ((p.lo r:ℤ)-p.nlo r) - E + -(a:ℤ)) =
      (↑(576460752303423488+p.lo r-(E+p.nlo r+a):ℕ):ℤ) := by omega
  have hieq : (576460752303423488:ℤ) + ((p.hi r:ℤ)-p.nhi r)+E+b=
      (↑(576460752303423488+p.hi r+E+b:ℕ):ℤ)-p.nhi r := by omega
  rw [Nat.cast_zero,Nat.cast_ofNat,loweq,hieq]

theorem row_exact {u : Params} {m : Matrices} {v : Input} {d : ℕ → N} {z : ℕ → Node}
    {w : U} {t : Rear} (hu : u.Exact m) (hv : Prepared v) (hz : Nodes d z)
    (hw : w.Agrees t) (he : w.e.b=0) {r : ℕ} (hr : r<64) :
    (rowAt m z t r (errAt m v z t r)).asI=(row u m v d w r).asI := by
  obtain ⟨l,h⟩ := bands_exact hu hz hr le_rfl
  exact twoEnds (hw.y.2 r) l h (error_exact hu hv hz hw he hr)

theorem coords_pass {u : Params} {m : Matrices} {v : Input} {d : ℕ → N} {z : ℕ → Node}
    {w : U} {t : Rear} (hu : u.Exact m) (hv : Prepared v) (hz : Nodes d z)
    (hw : w.Agrees t) (he : w.e.b=0) (good : all 64 (fun r => (row u m v d w r).good)=true) :
    (coords m v z t).pass=true := by
  simp only [coords,all_iff]
  intro r hr
  apply Bool.and_eq_true_iff.mpr
  constructor
  · rw [Z.ge0_true,error_exact hu hv hz hw he hr]
    exact Int.natCast_nonneg _
  · rw [R.good_eq,row_exact hu hv hz hw he hr,← R.good_eq]
    exact all_iff.mp good _ hr

theorem coords_box {u : Params} {m : Matrices} {v : Input} {d : ℕ → N} {z : ℕ → Node}
    {w : U} {t : Rear} (hu : u.Exact m) (hv : Prepared v) (hz : Nodes d z)
    (hw : w.Agrees t) (he : w.e.b=0) {y : Vec} (same : sameBox (row u m v d w) y=true) :
    sameBox (coords m v z t).vals y=true := by
  simp only [sameBox,all_iff,Bool.and_eq_true,Z.le_true] at same ⊢
  intro r hr
  have e := row_exact hu hv hz hw he hr
  have l := congrArg SPA.I.lo e
  have h := congrArg SPA.I.hi e
  simp only [R.asI] at l h
  simp only [coords,l,h]
  exact same r hr

def checkedParts (pass : Bool) (v : Input) (f : F) (d : ℕ → N) (w : U) (z y : Vec) : Bool :=
  pass && Nat.ble 1 v.q.nat && v.dq.ge0 && v.tail.ge0 &&
    all 64 (fun j => (v.center j).ge0 && (v.radii j).ge0 && (v.top j).ge0) &&
    f.a.pass && f.b.pass && f.c.pass && f.r.pass &&
    all 1235 (fun j => (d j).ok) &&
    w.y.pass && w.d.pass && w.e.pass && w.j.pass && Nat.beq w.e.b 0 &&
    all 64 (fun j => (z j).good) && sameBox z y
private theorem unpack (pass : Bool) (v : Input) (f : F) (d : ℕ → N) (w : U) (z y : Vec)
    (h : checkedParts pass v f d w z y=true) :
    pass=true ∧ Prepared v ∧ (f.a.pass=true ∧ f.b.pass=true ∧ f.c.pass=true ∧ f.r.pass=true) ∧
    all 1235 (fun j => (d j).ok)=true ∧
    (w.y.pass=true ∧ w.d.pass=true ∧ w.e.pass=true ∧ w.j.pass=true) ∧ w.e.b=0 ∧
    all 64 (fun j => (z j).good)=true ∧ sameBox z y=true := by
  simp only [checkedParts,Bool.and_eq_true,Nat.ble_eq,Nat.beq_eq] at h
  obtain ⟨⟨⟨⟨⟨⟨⟨h,wy⟩,wd⟩,we⟩,wj⟩,wb⟩,good⟩,same⟩ := h
  obtain ⟨⟨⟨⟨⟨h,fa⟩,fb⟩,fc⟩,fr⟩,dn⟩ := h
  obtain ⟨⟨⟨⟨ht,q⟩,dq⟩,tail⟩,sign⟩ := h
  have hv : Prepared v := by
    refine ⟨q,dq,tail,?_⟩
    intro j hj
    obtain ⟨⟨c,r⟩,p⟩ := Bool.and_eq_true_iff.mp (all_iff.mp sign j hj) |>.imp_left Bool.and_eq_true_iff.mp
    exact ⟨c,r,p⟩
  exact ⟨ht,hv,⟨fa,fb,fc,fr⟩,dn,⟨wy,wd,we,wj⟩,wb,good,same⟩

private theorem join (p q r : Bool) (o : Output) (y : Vec) (ht : p=true) (fp : q=true)
    (wp : r=true) (cp : o.pass=true) (cb : sameBox o.vals y=true) :
    (p && (q && r && o.pass) && sameBox o.vals y)=true := by
  exact Bool.and_eq_true_iff.mpr ⟨Bool.and_eq_true_iff.mpr ⟨ht,
    Bool.and_eq_true_iff.mpr ⟨Bool.and_eq_true_iff.mpr ⟨fp,wp⟩,cp⟩⟩,cb⟩

def fast (u : Params) (e : Digits) (m : Matrices) (pass : Bool) (v : Input) (y : Vec) : Bool :=
  let f := prepareF u m v
  let d := node u e v f
  let w := prepareU u m d
  let z := row u m v d w
  checkedParts pass v f d w z y

private theorem join_transform (e : Digits) (m : Matrices) (v : Input) (pass : Bool) (y : Vec)
    (ht : pass=true) (hp : (front m v).pass=true)
    (hw : (rear m (damp e m v (front m v))).pass=true)
    (hc : (coords m v (damp e m v (front m v)) (rear m (damp e m v (front m v)))).pass=true)
    (hb : sameBox (coords m v (damp e m v (front m v)) (rear m (damp e m v (front m v)))).vals y=true) :
    (pass && (transform e m v).pass && sameBox (transform e m v).vals y)=true := by
  unfold transform
  exact join _ _ _ _ _ ht hp hw hc hb

theorem inner {u : Params} {e : Digits} {m : Matrices} (hu : u.Exact m)
    {pass : Bool} {v : Input} {y : Vec} (h : fast u e m pass v y=true) :
    (pass && (transform e m v).pass && sameBox (transform e m v).vals y)=true := by
  unfold fast at h
  obtain ⟨ht,hv,F,hd,W,he,hgood,hsame⟩ :=
    unpack pass v (prepareF u m v) (node u e v (prepareF u m v))
      (prepareU u m (node u e v (prepareF u m v)))
      (row u m v (node u e v (prepareF u m v)) (prepareU u m (node u e v (prepareF u m v)))) y h
  have hf := front_agrees hu hv
  have hz := nodes_eq hu hv hf hd
  have hw := rear_agrees hu hz
  exact join_transform e m v pass y ht
    (hf.pass F.1 F.2.1 F.2.2.1 F.2.2.2)
    (hw.pass W.1 W.2.1 W.2.2.1 W.2.2.2)
    (coords_pass hu hv hz hw he hgood)
    (coords_box hu hv hz hw he hsame)

#print axioms inner

def test (u : Params) (a : Model) (k i : ℕ) (x y : Vec) : Bool :=
  let t := prepare a.tables x k i
  fast u a.digits a.matrices t.1 t.2 y

theorem correct {u : Params} {a : Model} (hu : u.Exact a.matrices)
    {k i : ℕ} {x y : Vec} (h : test u a k i x y=true) : a.check k i x y=true := by
  let v := prepare a.tables x k i
  let z := transform a.digits a.matrices v.2
  change (v.1 && z.pass && sameBox z.vals y)=true
  exact inner (e:=a.digits) (pass:=v.1) (v:=v.2) (y:=y) hu h

#print axioms correct

end OrbitPanel.Speed
