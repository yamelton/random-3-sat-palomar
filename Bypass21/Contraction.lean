module
public import Bypass21.Coordinates
import all Bypass21.Coordinates
public import Bypass21.Columns
import all Bypass21.Columns
public import TrackBatch.CovarianceBridge
import all TrackBatch.CovarianceBridge
@[expose] public section


/-! Exact covariance products at the new positions. For like parity,
the triangular part below the diagonal is never read. -/
namespace Bypass21.Contraction
open ThreeSat ThreeSat.Discount TrackPower TrackBatch TrackBatch.Radix Finset
open TrackBatch.Coordinates (key)
open TrackBatch.Covariance (Family Table cell value offset signedValue Products)
set_option maxHeartbeats 260000
set_option maxRecDepth 8192

def available (b c : Bool) (i j : Nat) := (!(b == c)) || Nat.ble i j

def next (A V : Family) (w : Nat) (b c : Bool) (i j : Nat) :=
  bif available b c i j then Covariance.rowAt A V w i j else 1

def Row (A V : Family) (w : Nat) (b c : Bool) (i z : Nat) :=
  Dense.assemble 128 (next A V w b c i) 384 0 = (z,true)

theorem row_eq {A V : Family} {w i z : Nat} {b c : Bool}
    (h : Row A V w b c i z) (j : Nat) (hj : j < 384) (hij : b=c → i ≤ j) :
    (Dense.digit 128 z j:Int) - offset = signedValue A V (key w i) (key w j) := by
  have hh : (Dense.assemble 128 (next A V w b c i) 384 0).2 = true := by rw [h]
  have hd := Dense.extract hh j hj
  have hp := Dense.bounds hh j hj
  have he : available b c i j = true := by
    cases b <;> cases c <;> simp [available,Nat.ble_eq] at hij ⊢ <;> assumption
  rw [h,Nat.zero_add] at hd
  rw [Nat.zero_add] at hp
  rw [hd]
  rw [next,he,cond_true] at hp ⊢
  exact Covariance.raw_eq hp.1

theorem table_eq {A V : Family} {w : Nat} {x : Table} {b c : Bool}
    (h : Index.Segment (Row A V w b c) 0 384 x) (i : Nat) (hi : i < 384)
    (j : Nat) (hj : j < 384) (hij : b=c → i ≤ j) :
    value x i j = signedValue A V (key w i) (key w j) :=
  row_eq (Index.atIndex h _ hi) _ hj hij

def Signed (b c : Bool) (x : Table) :=
  let u := Replay.run positions b c
  u.1 = true ∧ ∀ i < 384, ∀ j < 384, (b=c → i ≤ j) → value x i j = Batch.get u.2 i j

open ThreeSat.Batch (orders mult slice chart Entry Ready cov parts)
open TrackBatch.WeightRows (proposed proposed_eq)
variable {b c : Bool} {X : Nat → Data} {A B V : Family}

theorem mult_eq (hX : Rows.Matches proposed X) {m n : Nat}
    (hm : m < orders false) (hn : n < orders false) (i : Nat) (hi : i < G) :
    Linear.val (mult Replay.packed (slice (chart false) b c m n).data) i =
      Rows.weighted proposed b c m n i := by
  rw [mult,Linear.val_tab _ hi,Rows.weighted,Rows.amount,Linear.dot_eq,
    Replay.packed,Phase.get _ hi]
  apply congrArg (fun v : Int => v / Discount.unit)
  refine sum_congr rfl fun j hj => ?_
  have h := mem_range.mp hj
  rw [Linear.row_val _ h, Rows.price_correct proposed_eq hi (hX i hi)]
  rw [show ∀ x : Linear.Big, (Linear.pack G x).data = x from fun _ => rfl, Discount.tab,
    Slices.data_eq (b:=b) (c:=c) hm hn j h]

theorem signed_eq (hX : Rows.Matches proposed X)
    (hA : Slices.FamilySpec true b c A) (hB : Slices.FamilySpec false b c B)
    (hV : Products X B V) {p q : Entry} (hp : Ready p) (hq : Ready q) :
    signedValue A V p q = cov (Replay.store true b c) (Replay.store false b c) p q := by
  have ha : Represents false 128 G Slices.bias Slices.cap (A p.1 q.1)
      (Slices.centered true b c p.1 q.1) := (hA.cell hp.1 hq.1).data
  have hv := Rows.output_data hX (hB.cell hp.2 hq.2) (hV.cell hp.2 hq.2)
  have hw : G * G * (Slices.cap * Weighted.cap) < base 128 := by decide +kernel
  rw [signedValue,inner_eq (by decide : 0 < G) hw ha hv,cov,Replay.store_entry hp.1 hq.1,
    Replay.store_entry hp.2 hq.2]
  simp only [Replay.selectPart,if_true,Bool.false_eq_true,if_false,parts,Linear.exactDot_eq]
  refine sum_congr rfl fun i hi => ?_
  have h := mem_range.mp hi
  rw [Slices.data_eq hp.1 hq.1 i h,mult_eq hX hp.2 hq.2 i h]

theorem signed (hX : Rows.Matches proposed X)
    (hA : Slices.FamilySpec true b c A) (hB : Slices.FamilySpec false b c B)
    (hV : Products X B V) {x : Table}
    (ht : Index.Segment (Row A V Bypass21.Coordinates.word b c) 0 384 x) :
    Signed b c x := by
  change (Replay.run positions b c).1 = true ∧
    ∀ i < 384, ∀ j < 384, (b=c → i ≤ j) → value x i j = Batch.get (Replay.run positions b c).2 i j
  rw [Replay.run_eq]
  simp only [Bool.and_eq_true]
  refine ⟨⟨hA.passed,hB.passed⟩,?_⟩
  intro i hi j hj hij
  have hi' : i < positions.size := by rwa [Bypass21.Coordinates.size]
  have hj' : j < positions.size := by rwa [Bypass21.Coordinates.size]
  change value x i j = Batch.get (Batch.cross (Replay.store true b c) (Replay.store false b c) positions) i j
  rw [table_eq ht i hi j hj hij,Batch.cross_ok hi' hj',Bypass21.Coordinates.atKey hi,Bypass21.Coordinates.atKey hj]
  exact signed_eq hX hA hB hV (Bypass21.Coordinates.bounds hi) (Bypass21.Coordinates.bounds hj)

#print axioms signed
end Bypass21.Contraction
