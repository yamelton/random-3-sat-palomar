module
public import TrackBatch.ColumnBase
import all TrackBatch.ColumnBase
public import ThreeSat.Linear.Split
import all ThreeSat.Linear.Split
public import Mathlib.Tactic.NormNum
@[expose] public section


/-! Every cached point is checked once. A common error bound lets us
discard radii before the much larger family of products is formed. -/
namespace TrackBatch.Columns
open ThreeSat ThreeSat.Enclosure ThreeSat.Batch

set_option exponentiation.threshold 1024
set_option maxRecDepth 8192
set_option maxHeartbeats 600000

def Correct (L E : Nat) (z : Box) (u : Nat) : Prop :=
  -(L:Int) ≤ z.mid ∧ z.mid ≤ L ∧ 0 ≤ z.err ∧ z.err ≤ E ∧
    z.mid + (L:Int) = u

def src (a b : Bool) (p : Weights.Key) (m : Nat) := axis b (Weights.values a 20 p m)

def scaledSrc (a b : Bool) (p : Weights.Key) (m : Nat) :=
  Weights.wt a 20 p * src a b p m

def Stored (a : Bool) (p : Weights.Key) (r : Row) : Prop :=
  ∀ m < orders a, ∀ b : Bool,
    Correct xLimit exLimit (src a b p m) (digit (r.x b) m) ∧
    Correct yLimit eyLimit (scaledSrc a b p m) (digit (r.y b) m)

theorem stored {a : Bool} {p : Weights.Key} {w : Box} {r : Row}
    (hw : Weights.wt a 20 p = w) (h : matchesRow a p w r = true) : Stored a p r := by
  intro m hm b
  rw [scaledSrc, hw]
  have he := List.all_eq_true.mp h m (List.mem_range.mpr hm)
  simp only [matchesAt, tests, Bool.and_eq_true, decide_eq_true_eq] at he
  cases b
  · exact ⟨he.1.1.1,he.1.2⟩
  · exact ⟨he.1.1.2,he.2⟩

private theorem mag_le {L E : Nat} {z : Box} {u : Nat} (h : Correct L E z u) :
    mag z.mid ≤ (L:Int) :=
  max_le h.2.1 (neg_le.mp h.1)

def unitErr : Int := 2^205

theorem err_pair {x y : Box} {u v : Nat}
    (hx : Correct xLimit exLimit x u) (hy : Correct yLimit eyLimit y v) :
    (x*y).err ≤ unitErr := by
  have he₁ := mul_le_mul (mag_le hx) hy.2.2.2.1 hy.2.2.1 (Int.ofNat_zero_le _)
  have he₂ := mul_le_mul_of_nonneg_left (add_le_add (mag_le hy) hy.2.2.2.1) hx.2.2.1
  have he₃ := mul_le_mul_of_nonneg_right hx.2.2.2.1
    (add_nonneg (Int.ofNat_zero_le yLimit) (Int.ofNat_zero_le eyLimit))
  change (mag x.mid*y.err + x.err*(mag y.mid+y.err))/D + 2 ≤ unitErr
  exact le_trans (add_le_add_right
    (Int.ediv_le_ediv (show 0 < D by decide +kernel) (add_le_add he₁ (he₂.trans he₃))) _) (by decide +kernel)

theorem fit_extent {n : Nat} (hn : n ≤ 360) : (n:Int)*unitErr*S ≤ D := by
  exact le_trans (mul_le_mul_of_nonneg_right
    (mul_le_mul_of_nonneg_right (Int.ofNat_le.mpr hn) (by decide +kernel : 0 ≤ unitErr))
    (by decide +kernel : 0 ≤ S)) (by decide +kernel)

end TrackBatch.Columns
