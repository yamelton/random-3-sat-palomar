module
public import ThreeSat.Batch.Cache
import all ThreeSat.Batch.Cache
public import TrackBatch.Weighted
import all TrackBatch.Weighted
@[expose] public section


/-! Identification of packed vectors with the exact slices used by
the published checker. The separate error and norm guards are preserved. -/
namespace TrackBatch.Slices
open ThreeSat ThreeSat.Enclosure ThreeSat.Batch ThreeSat.Discount Columns Radix Finset
set_option maxHeartbeats 35000
set_option Elab.async false
set_option maxRecDepth 8192

variable {a b c : Bool} {m n : Nat}

theorem source_eq (hm : m < orders a) (hn : n < orders a) (i : Nat) (hi : i < G) :
    aggregate b c m n (Phase.lookup (chart a) i) = sourceSum a b c m n i := by
  have he (p : Weights.Key) :
      component b c m n (term a p) = atom a b c m n p := by
    rw [component,term_source _ _ hm,term_scale _ _ hn]
    cases c <;> rfl
  rw [chart,Phase.get _ hi,aggregate,List.foldl_map]
  simp only [he]
  rfl

private theorem asLookup (T : Linear.Big) (i : Nat) :
    Linear.val T i = Phase.lookup T i := rfl

theorem data_eq (hm : m < orders a) (hn : n < orders a) (i : Nat) (hi : i < G) :
    Linear.val (slice (chart a) b c m n).data i = centered a b c m n i := by
  simp only [Batch.slice]
  let f (i : Nat) := aggregate b c m n (Phase.lookup (chart a) i)
  let T := Phase.arr G f
  let v := T.map Batch.center
  change Linear.val v i = _
  have ht : T.size = G := size_arr _ _
  rw [asLookup]
  unfold v
  rw [lookup_map (i:=i) (T:=T) (by rwa [ht]),show T = Phase.arr G f from rfl,Phase.get _ hi]
  unfold f
  rw [source_eq hm hn i hi]
  rfl

theorem slice_ok {z : Data} (hm : m < orders a) (hn : n < orders a)
    (h : Side a b c m n z) : (slice (chart a) b c m n).ok = true := by
  simp only [Batch.slice,Bool.and_eq_true,decide_eq_true_eq]
  let f (i : Nat) := aggregate b c m n (Phase.lookup (chart a) i)
  let T := Phase.arr G f
  let v := T.map Batch.center
  have ht : T.size = G := size_arr _ _
  change T.all fit = true ∧ (Linear.stats v G).1 ≤ 2*S
  rw [Linear.sum_stats]
  constructor
  · apply Array.all_eq_true.mpr
    intro i hi
    have hu : i < G := by rwa [ht] at hi
    rw [← lookup_eq hi,show T = Phase.arr G f from rfl,Phase.get _ hu]
    unfold f
    rw [source_eq hm hn i hu]
    exact h.fits i hu
  · refine le_trans (le_of_eq ?_) h.norm
    refine sum_congr rfl fun i hi => ?_
    have he := data_eq (b:=b) (c:=c) hm hn i (mem_range.mp hi)
    simp only [Batch.slice] at he
    change Linear.val v i = _ at he
    rw [he]

abbrev Family := Nat → Nat → Data

def FamilySpec (a b c : Bool) (x : Family) :=
  Index.Segment (fun m => Index.Segment (Side a b c m) 0 (orders a)) 0 (orders a) x

theorem FamilySpec.cell {x : Family} (h : FamilySpec a b c x)
    (hm : m < orders a) (hn : n < orders a) : Side a b c m n (x m n) :=
  Index.atIndex (Index.atIndex h _ hm) _ hn

private theorem all_arr {α : Type} [Inhabited α] {N : Nat} {f : Nat → α} {g : α → Bool}
    (h : ∀ i < N, g (f i) = true) : (Phase.arr N f).all g = true := by
  apply Array.all_eq_true.mpr
  intro i hi
  have hi' : i < N := by rwa [size_arr] at hi
  rw [← lookup_eq hi,Phase.get _ hi']
  exact h i hi'

theorem FamilySpec.passed {x : Family} (h : FamilySpec a b c x) : testSide a b c = true := by
  unfold testSide sides entries
  refine all_arr (fun i hi => all_arr (fun j hj => ?_))
  exact slice_ok hi hj (h.cell hi hj)

end TrackBatch.Slices
