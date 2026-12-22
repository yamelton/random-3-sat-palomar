module
public import TrackBatch.Covariance
import all TrackBatch.Covariance
public import TrackBatch.Gram
import all TrackBatch.Gram
@[expose] public section


namespace TrackBatch.Schur
open ThreeSat ThreeSat.Batch TrackPower Covariance

set_option maxHeartbeats 150000
set_option maxRecDepth 8192

def normal : Nat := 72057594037927936
def large : Nat := 1000000000000000000
def scale : Nat := 35184372088832
def denom := Nat.mul (Nat.mul scale scale) large

def levyN (m u : Nat) :=
  Nat.div (Nat.mul normal (Nat.mul (Nat.mul 50000359 u) u))
    (Nat.mul (Nat.mul (Nat.mul 35900000 large) (Nat.add m 1)) (Nat.add m 2))

def d (t i j : Nat) := bif Nat.beq i j then t else 0

def encoded (m u v p q i j : Nat) :=
  let t := Nat.mul normal (Nat.mul (Nat.mul 2 u) v)
  let x := Nat.add (Nat.mul (Nat.add Gram.code (d normal i j)) denom) (Nat.mul t p)
  let y := Nat.add (Nat.mul (d (levyN m u) i j) denom) (Nat.mul t q)
  Nat.div (Nat.sub x y) denom

private theorem levy_eq (m u : Nat) : (levyN m u:Int) = levy m u := by
  change (((normal*(50000359*u*u)/(35900000*large*(m+1)*(m+2)):Nat)):Int) = _
  rw [Int.natCast_ediv]
  push_cast
  rfl

private theorem d_eq (m u i j : Nat) :
    (d normal i j:Int) - d (levyN m u) i j =
      Linear.delta (Linear.norm - levy m u) i j := by
  by_cases h : i = j
  · subst j
    rw [d,d,Nat.beq_refl,cond_true,cond_true,levy_eq,Linear.delta,if_pos rfl]
    rfl
  · have hh : Nat.beq i j = false := Bool.eq_false_iff.mpr (by simpa using h)
    simp [d,hh,Linear.delta,h]

private theorem cast_denom : (denom:Int) = S*S*10^18 := by decide +kernel
private theorem cast_normal : (normal:Int) = Linear.norm := by decide +kernel

theorem encoded_eq {m u v p q i j : Nat} (h : 0 < encoded m u v p q i j) :
    (encoded m u v p q i j:Int) - Gram.code =
      entry m u v ((p:Int)-q) i j := by
  let t := normal*(2*u*v)
  let x := (Gram.code + d normal i j)*denom + t*p
  let y := d (levyN m u) i j *denom + t*q
  let a := Linear.delta (Linear.norm - levy m u) i j
  let b := Linear.norm*(2*(u:Int)*v*((p:Int)-q))
  have he : (x:Int) - y = b + a*denom + (Gram.code:Int)*denom := by
    unfold x y t b a
    push_cast
    rw [cast_normal,← d_eq]
    ring
  have hd : denom ≠ 0 := by decide +kernel
  have hr := Columns.unbias hd he h
  change (((x-y)/denom:Nat):Int)-Gram.code = a + b/(S*S*10^18)
  rw [hr,add_sub_cancel_right,Int.add_mul_ediv_right _ _ (by omega),cast_denom,add_comm]

structure Inputs where
  x : Table
  y : Table
  z : Table
  t : Table

def number (v : Inputs) (w i j : Nat) :=
  encoded (Coordinates.key w i).1 (Coordinates.value w i) (Coordinates.value w j)
    (Nat.add (cell v.x i j) (cell v.t i j))
    (Nat.add (cell v.y i j) (cell v.z i j)) i j

def Row (v : Inputs) (w i r : Nat) :=
  Dense.assemble 64 (number v w i) 336 0 = (r,true)

def panel (b c : Bool) :=
  pass (weights (Discount.caps (Reference.marks Reference.atoms))) positions
    (chart true) (chart false) b c

def source : Linear.Grid :=
  matrix positions sizes (panel false false).2 (panel false true).2
    (panel true false).2 (panel true true).2

structure Accurate (v : Inputs) : Prop where
  x : Signed false false v.x
  y : Signed false true v.y
  z : Signed true false v.z
  t : Signed true true v.t

theorem matrix_eq {v : Inputs} (h : Accurate v) {r : Table}
    (hx : Index.Segment (Row v Coordinates.word) 0 336 r) :
    ∀ i < 336, ∀ j < 336, Gram.decode (Dense.lane r) i j = source i j := by
  intro i hi j hj
  have hp := Dense.row_ok (g:=number v Coordinates.word) (rows:=r) (i:=i) (n:=336)
    (Index.atIndex hx _ hi) j hj
  rw [Gram.decode,hp.1,number,encoded_eq hp.2.1,source,matrix,
    Coordinates.atKey hi,Coordinates.atValue hi,Coordinates.atValue hj]
  congr 1
  unfold addend
  have eh (a b : Bool) {x : Table} (hs : Signed a b x) :
      Batch.get (panel a b).2 i j = value x i j := (hs.2 i hi j hj).symm
  rw [eh _ _ h.x,eh _ _ h.y,eh _ _ h.z,eh _ _ h.t]
  unfold value
  change (((cell v.x i j+cell v.t i j:Nat):Int)) -
    ((cell v.y i j+cell v.z i j:Nat):Int) = _
  push_cast
  ring

theorem passed {v : Inputs} (h : Accurate v) {r : Table}
    (hx : Index.Segment (Row v Coordinates.word) 0 336 r) (p : Gram.Plan)
    (hg : Gram.verify (Dense.lane r) 336 slack tol p = true) :
    decide (Batch.tests = true) = true := by
  have he := Gram.replay_of_eq _ _ _ _ _ hg (matrix_eq h hx)
  apply decide_eq_true
  change Batch.check positions sizes (panel false false) (panel false true)
    (panel true false) (panel true true) = true
  rw [Batch.check,Coordinates.size]
  exact Bool.and_eq_true_iff.mpr ⟨Bool.and_eq_true_iff.mpr
    ⟨Bool.and_eq_true_iff.mpr ⟨Bool.and_eq_true_iff.mpr ⟨h.x.1,h.y.1⟩,h.z.1⟩,h.t.1⟩,he⟩

#print axioms TrackBatch.Schur.passed
end TrackBatch.Schur
