module
public import Bypass21.Contraction
import all Bypass21.Contraction
public import Bypass21.High
import all Bypass21.High
public import TrackBatch.Schur
import all TrackBatch.Schur
@[expose] public section


/-! Reconstruction of the 384-dimensional Schur matrix. The like-parity
tables supply one triangle each. The two orientations of the mixed table
supply the other two summands. -/
namespace Bypass21.Schur
open ThreeSat TrackPower TrackBatch
open TrackBatch.Covariance (Table cell value)
open TrackBatch.Schur (encoded encoded_eq)
open Bypass21.Contraction (Signed)
set_option maxHeartbeats 250000
set_option maxRecDepth 8192

structure Inputs where
  x : Table
  y : Table
  t : Table

def number (v : Inputs) (w i j : Nat) :=
  encoded (TrackBatch.Coordinates.key w i).1
    (TrackBatch.Coordinates.value w i) (TrackBatch.Coordinates.value w j)
    (Nat.add (cell v.x (min i j) (max i j)) (cell v.t (min i j) (max i j)))
    (Nat.add (cell v.y i j) (cell v.y j i)) i j

def Row (v : Inputs) (w i r : Nat) :=
  Dense.assemble 64 (number v w i) 384 0 = (r,true)

noncomputable def panel (b c : Bool) := Replay.run positions b c

noncomputable def source : Linear.Grid :=
  Replay.entry positions sizes (panel false false).2 (panel false true).2 (panel true true).2

structure Accurate (v : Inputs) : Prop where
  x : Signed false false v.x
  y : Signed false true v.y
  t : Signed true true v.t

theorem matrix_eq {v : Inputs} (h : Accurate v) {r : Table}
    (hx : Index.Segment (Row v Bypass21.Coordinates.word) 0 384 r) :
    ∀ i < 384, ∀ j < 384, Gram.decode (Dense.lane r) i j = source i j := by
  intro i hi j hj
  have hp := Dense.row_ok (g:=number v Bypass21.Coordinates.word) (rows:=r) (i:=i) (n:=384)
    (Index.atIndex hx _ hi) j hj
  rw [Gram.decode,hp.1,number,encoded_eq hp.2.1,source,Replay.entry,
    Bypass21.Coordinates.atKey hi,Bypass21.Coordinates.atValue hi,Bypass21.Coordinates.atValue hj]
  congr 1
  have eh (a b : Bool) {x : Table} (hs : Signed a b x) (p q : Nat)
      (hp : p < 384) (hq : q < 384) (he : a=b → p ≤ q) :
      Batch.get (panel a b).2 p q = Covariance.value x p q := (hs.2 p hp q hq he).symm
  have hr : min i j < 384 := by omega
  have hs : max i j < 384 := by omega
  have ho : min i j ≤ max i j := by omega
  rw [eh _ _ h.x _ _ hr hs (fun _ => ho),eh _ _ h.y _ _ hi hj (by simp),
    eh _ _ h.y _ _ hj hi (by simp),eh _ _ h.t _ _ hr hs (fun _ => ho)]
  unfold Covariance.value
  change (((cell v.x (min i j) (max i j)+cell v.t (min i j) (max i j):Nat):Int)) -
    ((cell v.y i j+cell v.y j i:Nat):Int) = _
  push_cast
  ring

theorem passed {v : Inputs} (h : Accurate v) {r : Table}
    (hx : Index.Segment (Row v Bypass21.Coordinates.word) 0 384 r) (p : Gram.Plan)
    (hg : Gram.verify (Dense.lane r) 384 Replay.slack Batch.tol p = true) :
    Tested := by
  have he := Gram.replay_of_eq _ _ _ _ _ hg (matrix_eq h hx)
  change Replay.check positions sizes (panel false false) (panel false true)
    (panel true true) = true
  rw [Replay.check,Bypass21.Coordinates.size]
  exact Bool.and_eq_true_iff.mpr ⟨Bool.and_eq_true_iff.mpr
    ⟨Bool.and_eq_true_iff.mpr ⟨h.x.1,h.y.1⟩,h.t.1⟩,he⟩

#print axioms passed
end Bypass21.Schur
