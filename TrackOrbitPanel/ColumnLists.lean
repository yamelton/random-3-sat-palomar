module
public import TrackOrbitPanel.QuickRun
import all TrackOrbitPanel.QuickRun
@[expose] public section


/-! Fold over the three long column lists in index order. The proof of each list uses the source matrix entries in groups of 65. The five exponential factors are evaluated explicitly with the original rounding. -/
namespace OrbitPanel.Speed
open Lean
set_option maxHeartbeats 180000
set_option maxRecDepth 8192
set_option Elab.async false

namespace ColumnLists
inductive ColumnList where
  | start
  | push (prev : ColumnList) (i p s : ℕ)
  deriving Inhabited

def gather (m : PM) (n : ℕ) : ColumnList :=
  iter n .start fun i t => t.push i (m.p i) (m.s i).n

noncomputable def sum (t : ColumnList) (x : ℕ → ℕ) : S :=
  ColumnList.rec (motive:=fun _ => S) ⟨0,0,0,0⟩ (fun _ i p s a =>
    let v := x i
    ⟨Nat.add a.p (Nat.mul p v),Nat.add a.b (Nat.mul s v),Nat.add a.total v,high a.max v⟩) t

noncomputable def project (u : Tune) (t : ColumnList) (x : ℕ → ℕ) : P :=
  let a := sum t x
  ⟨a.p,a.b,Nat.mul a.total u.err,Nat.ble (Nat.mul a.max u.width) (mask 192)⟩

theorem sum_eq (m : PM) (x : ℕ → ℕ) (n : ℕ) : sum (gather m n) x=accum m x n := by
  induction n with
  | zero => rfl
  | succ n ih =>
    unfold gather accum at *
    rw [iter_succ,iter_succ]
    rw [← ih]
    rfl

theorem project_eq (u : Tune) (m : PM) (x : ℕ → ℕ) (n : ℕ) :
    project u (gather m n) x=pm u m x n := by rw [project,sum_eq]; rfl

structure ProjectionLists where
  w : ColumnList
  x : ColumnList
  j : ColumnList

def table (m : Matrices) : ProjectionLists :=
  ⟨gather m.weights 1235,gather m.absWeights 1235,gather m.products 1235⟩

noncomputable def projectRows (u : Params) (r : ProjectionLists) (d : ℕ → N) : U :=
  ⟨project u.w r.w (fun i => (d i).c),
   project u.w r.w (fun i => (d i).d),
   project u.x r.x (fun i => (d i).e),
   project u.j r.j (fun i => (d i).l)⟩

theorem use_eq (u : Params) (m : Matrices) (d : ℕ → N) :
    projectRows u (table m) d = prepareU u m d := by
  simp only [projectRows,table,project_eq,prepareU]

def atDigit (a shiftScale p : ℕ) := lane 64 p (Nat.land (Nat.shiftRight a shiftScale) 255)

def lo (e : Digits) (a : ℕ) :=
  bif Nat.ble 73786976294838206464 a then 0 else
    let w := atDigit a 60 (e.lo 0)
    let x := md w (atDigit a 52 (e.lo 1))
    let y := md x (atDigit a 44 (e.lo 2))
    let z := md y (atDigit a 36 (e.lo 3))
    md (md z (atDigit a 28 (e.lo 4))) (Nat.sub G (Digits.rest a))

def hi (e : Digits) (a : ℕ) :=
  bif Nat.ble 73786976294838206464 a then 1 else
    let w := lane 64 (e.hi 0) (Digits.idx a 0)
    let x := mu w (lane 64 (e.hi 1) (Digits.idx a 1))
    let y := mu x (lane 64 (e.hi 2) (Digits.idx a 2))
    let z := mu y (lane 64 (e.hi 3) (Digits.idx a 3))
    low G (mu (mu z (lane 64 (e.hi 4) (Digits.idx a 4))) (Nat.sub 1152921504606846977 (Digits.rest a)))

private theorem identityLo (n : ℕ) : md G n=n := by
  change (2^60*n) >>> 60=n
  rw [Nat.shiftRight_eq_div_pow,Nat.mul_div_cancel_left _ (by decide)]

theorem up_ident (b n : ℕ) : up (Nat.mul (Nat.pow 2 b) n) b=n := by
  have hp : 0<2^b := by positivity
  rw [up_eq,nmul,show Nat.pow 2 b=2^b from rfl,Nat.shiftRight_eq_div_pow,add_comm,
    Nat.add_mul_div_left _ _ hp,Nat.div_eq_of_lt (by omega : 2^b-1<2^b),Nat.zero_add]

private theorem identityHi (n : ℕ) : mu G n=n := up_ident 60 n

theorem lo_eq (e : Digits) (a : ℕ) : lo e a=e.lowAt a := by
  have E : e.prodLo a 5=md (md (md (md (md G (atDigit a 60 (e.lo 0))) (atDigit a 52 (e.lo 1))) (atDigit a 44 (e.lo 2))) (atDigit a 36 (e.lo 3))) (atDigit a 28 (e.lo 4)) := rfl
  rw [Digits.lowAt,E,identityLo]
  rfl

theorem hi_eq (e : Digits) (a : ℕ) : hi e a=e.highAt a := by
  have p1 := (Digits.prodHi_next e a 0).trans (identityHi _)
  have p2 := (Digits.prodHi_next e a 1).trans (congrArg (fun t => mu t (lane 64 (e.hi 1) (Digits.idx a 1))) p1)
  have p3 := (Digits.prodHi_next e a 2).trans (congrArg (fun t => mu t (lane 64 (e.hi 2) (Digits.idx a 2))) p2)
  have p4 := (Digits.prodHi_next e a 3).trans (congrArg (fun t => mu t (lane 64 (e.hi 3) (Digits.idx a 3))) p3)
  have p5 := (Digits.prodHi_next e a 4).trans (congrArg (fun t => mu t (lane 64 (e.hi 4) (Digits.idx a 4))) p4)
  exact congrArg (fun t => bif Nat.ble 73786976294838206464 a then 1 else
      low G (mu t (Nat.sub 1152921504606846977 (Digits.rest a)))) p5.symm

def evaluateDigits (e : Digits) (x : P) (i head other q dq : ℕ) : N :=
  let mag := Nat.add head other
  let a := mu (x.nlo i) q
  let b := md (x.nhi i) q
  let radius := Nat.add (mu q mag) (mu dq (low 2305843009213693952 (Nat.add (x.mag i) mag)))
  let top := hi e (Nat.sub b radius)
  let l := lo e a
  let h := hi e b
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
    let bottom := lo e (Nat.sub (Nat.add a radius) (md (x.lo i) q))
    ⟨p,0,0,high (Nat.sub p bottom) (Nat.sub top p),top,Nat.ble p top || Nat.ble bottom p⟩


theorem evaluateDigits_eq (e : Digits) (x : P) (i head other q dq : ℕ) :
    evaluateDigits e x i head other q dq=evaluate e x i head other q dq := by
  simp only [evaluateDigits,evaluate,lo_eq,hi_eq]

def nodeValue (u : Params) (e : Digits) (v : Input) (f : F) (i : ℕ) : N :=
  let other := Nat.sub (Nat.add (Nat.add (f.c.hi i) (f.r.hi i))
    (mu (lane 160 u.tail i) v.tail.nat)) (Nat.add (f.c.nhi i) (f.r.nhi i))
  evaluateDigits e f.a i (f.b.hi i) other v.q.nat v.dq.nat


theorem nodeValue_eq (u : Params) (e : Digits) (v : Input) (f : F) :
    nodeValue u e v f=node u e v f := by
  funext i
  simp only [nodeValue,node,evaluateDigits_eq]

noncomputable def accelerated (r : ProjectionLists) (u : Params) (e : Digits) (m : Matrices) (pass : Bool) (v : Input) (y : Vec) : Bool :=
  let f := prepareF u m v
  let d := nodeValue u e v f
  let w := projectRows u r d
  let z := row u m v d w
  pass && Nat.ble 1 v.q.nat && v.dq.ge0 && v.tail.ge0 &&
    all 64 (fun j => (v.center j).ge0 && (v.radii j).ge0 && (v.top j).ge0) &&
    f.a.pass && f.b.pass && f.c.pass && f.r.pass &&
    all 1235 (fun j => (d j).ok) &&
    w.y.pass && w.d.pass && w.e.pass && w.j.pass && Nat.beq w.e.b 0 &&
    all 64 (fun j => (z j).good) && sameBox z y


theorem accelerated_eq (u : Params) (e : Digits) (m : Matrices) (pass : Bool) (v : Input) (y : Vec) :
    accelerated (table m) u e m pass v y=fast u e m pass v y := by
  simp only [accelerated,fast,checkedParts,nodeValue_eq,use_eq]

end ColumnLists
end OrbitPanel.Speed

namespace OrbitPanel.Speed.ColumnLists
open Lean
set_option maxHeartbeats 600000
set_option maxRecDepth 8192

def extend (m : PM) (start n : ℕ) (t : ColumnList) :=
  iter n t fun i a =>
    let j := Nat.add start i
    a.push j (m.p j) (m.s j).n

theorem chunk (m : PM) (t : ColumnList) (start n : ℕ) (y : ColumnList) (prev : gather m start=t)
    (step : extend m start n t=y) : gather m (start+n)=y := by
  rw [← step]
  clear step y
  induction n with
  | zero => exact prev
  | succ n ih =>
    rw [← Nat.add_assoc]
    unfold gather extend at *
    rw [iter_succ,iter_succ,ih]
    rfl

def verifyList (tag key : Name) (m : Expr) : CoreM Unit := do
  let tape := mkConst `OrbitPanel.Speed.ColumnLists.ColumnList
  let ref := mkApp (mkConst `Eq.refl [.succ .zero]) tape
  let mut t := mkConst `OrbitPanel.Speed.ColumnLists.ColumnList.start
  let mut prev := t
  let mut proof := mkApp ref t
  for i in [:1235] do
    let a := mkConst (Rows.field tag i)
    let p := mkApp (mkConst `OrbitPanel.Column.packed) a
    let s := mkApp (mkConst `OrbitPanel.Column.shift) a
    t := mkApp4 (mkConst `OrbitPanel.Speed.ColumnLists.ColumnList.push) t (mkRawNatLit i) p s
    if i%65=64 then
      let nm := Name.num key (i/65)
      Rows.define nm tape t
      t := mkConst nm
      let total := mkApp2 (mkConst `OrbitPanel.Speed.ColumnLists.gather) m (mkRawNatLit (i+1))
      let statement := mkApp3 (mkConst `Eq [.succ .zero]) tape total t
      let cert := mkApp7 (mkConst `OrbitPanel.Speed.ColumnLists.chunk) m prev (mkRawNatLit (i-64))
        (mkRawNatLit 65) t proof (mkApp ref t)
      let name := if i=1234 then key ++ `valid else nm ++ `part
      Rows.prove name statement cert
      proof := mkConst name
      prev := t
  Rows.define key tape t

end OrbitPanel.Speed.ColumnLists
