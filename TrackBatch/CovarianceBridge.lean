module
public import TrackBatch.Covariance
import all TrackBatch.Covariance
public import TrackBatch.SliceBridge
import all TrackBatch.SliceBridge
public import TrackBatch.ProposedCheck
import all TrackBatch.ProposedCheck
@[expose] public section


namespace TrackBatch.Covariance
open ThreeSat ThreeSat.Discount ThreeSat.Batch Radix Finset

set_option maxHeartbeats 150000
set_option maxRecDepth 8192

variable {b c : Bool} {X : Nat → Data} {A B V : Family}

def Products (X : Nat → Data) (B V : Family) :=
  Index.Segment (fun m =>
    Index.Segment (fun n => Weighted.Output X (B m n)) 0 (orders false))
      0 (orders false) V

theorem Products.cell {m n : Nat} (h : Products X B V)
    (hm : m < orders false) (hn : n < orders false) :
    Weighted.Output X (B m n) (V m n) :=
  Index.atIndex (Index.atIndex h _ hm) _ hn

theorem mult_eq (hX : WeightRows.Matches WeightRows.proposed X) {m n : Nat}
    (hm : m < orders false) (hn : n < orders false) (i : Nat) (hi : i < G) :
    Linear.val (mult Batch.packed (slice (chart false) b c m n).data) i =
      Weighted.weighted WeightRows.proposed b c m n i := by
  rw [mult,Linear.val_tab _ hi,Weighted.weighted,Weighted.amount,Linear.dot_eq,
    Batch.packed,weights,Phase.get _ hi]
  apply congrArg (fun v : Int => v / Discount.unit)
  refine sum_congr rfl fun j hj => ?_
  have h := mem_range.mp hj
  rw [Linear.row_val _ h, WeightRows.price_correct WeightRows.proposed_eq hi (hX i hi)]
  rw [show ∀ x : Linear.Big, (Linear.pack G x).data = x from fun _ => rfl, Discount.tab,
    Slices.data_eq (b:=b) (c:=c) hm hn j h]

theorem signed_eq (hX : WeightRows.Matches WeightRows.proposed X)
    (hA : Slices.FamilySpec true b c A) (hB : Slices.FamilySpec false b c B)
    (hV : Products X B V) {p q : Entry} (hp : Ready p) (hq : Ready q) :
    signedValue A V p q = cov (store true b c) (store false b c) p q := by
  have ha : Represents false 128 G Slices.bias Slices.cap (A p.1 q.1)
      (Slices.centered true b c p.1 q.1) := (hA.cell hp.1 hq.1).data
  have hv := Weighted.output_data hX (hB.cell hp.2 hq.2) (hV.cell hp.2 hq.2)
  have hw : G * G * (Slices.cap * Weighted.cap) < base 128 := by decide +kernel
  rw [signedValue,inner_eq (by decide : 0 < G) hw ha hv,cov,store_entry hp.1 hq.1,
    store_entry hp.2 hq.2]
  simp only [selectPart,if_true,Bool.false_eq_true,if_false,parts,Linear.exactDot_eq]
  refine sum_congr rfl fun i hi => ?_
  have h := mem_range.mp hi
  rw [Slices.data_eq hp.1 hq.1 i h,mult_eq hX hp.2 hq.2 i h]

theorem signed (hX : WeightRows.Matches WeightRows.proposed X)
    (hA : Slices.FamilySpec true b c A) (hB : Slices.FamilySpec false b c B)
    (hV : Products X B V) {x : Table}
    (ht : Index.Segment (Row A V Coordinates.word) 0 336 x) :
    Signed b c x := by
  change (run positions b c).1 = true ∧
    ∀ i < 336, ∀ j < 336, value x i j = Batch.get (run positions b c).2 i j
  rw [run_eq]
  simp only [Bool.and_eq_true]
  refine ⟨⟨hA.passed,hB.passed⟩,?_⟩
  intro i hi j hj
  have hi' : i < positions.size := by rwa [Coordinates.size]
  have hj' : j < positions.size := by rwa [Coordinates.size]
  change value x i j = Batch.get (cross (store true b c) (store false b c) positions) i j
  rw [table_eq ht i hi j hj,cross_ok hi' hj',Coordinates.atKey hi,Coordinates.atKey hj]
  exact signed_eq hX hA hB hV (Coordinates.bounds hi) (Coordinates.bounds hj)

#print axioms TrackBatch.Covariance.signed
end TrackBatch.Covariance
