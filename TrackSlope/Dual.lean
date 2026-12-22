module
public import TrackPower.Window
import all TrackPower.Window
public import TrackMidpoint.Prefix
import all TrackMidpoint.Prefix
public import TrackStability.Arithmetic
import all TrackStability.Arithmetic
@[expose] public section


/-! Remove both input biases after a packed sum of scalar times row
products. The signed Euclidean division agrees with Roll.inner even
when the original contraction is negative. -/
namespace TrackSlope.Dual
open ThreeSat ThreeSat.Radar TrackMidpoint TrackPower TrackStability Finset
set_option maxHeartbeats 1500000
set_option maxRecDepth 8192

def unbias (s w total colSum j : ℕ) : Z :=
  let p := Nat.add (Dense.digit 128 w j) (Nat.mul s (2^97))
  let n := Nat.add (Nat.mul total (2^47)) (Nat.mul colSum (2^50))
  (Z.mk p n).byNat 140737488355328

theorem unbias_sum {s w total colSum j : ℕ} (a b : ℕ → ℤ)
    (ha : ∀ l < s, -(2^50) ≤ a l) (hb : ∀ l < s, -(2^47) ≤ b l)
    (hw : Dense.digit 128 w j = ∑ l ∈ range s, (a l+2^50).toNat * (b l+2^47).toNat)
    (ht : total = ∑ l ∈ range s, (a l+2^50).toNat)
    (hc : colSum = ∑ l ∈ range s, (b l+2^47).toNat) :
    (unbias s w total colSum j).val = (∑ l ∈ range s, a l*b l)/S := by
  rw [unbias,Z.val_byNat,Z.val]
  change (((Dense.digit 128 w j + s*2^97:ℕ):ℤ)-((total*2^47+colSum*2^50:ℕ):ℤ))/S = _
  rw [hw,ht,hc]
  simp only [Int.natCast_add,Int.natCast_mul,Int.natCast_pow,Nat.cast_ofNat,Nat.cast_sum]
  congr 1
  rw [show (s:ℤ)*2^97 = ∑ _ ∈ range s, (2:ℤ)^97 by simp, sum_mul,sum_mul,
    ← sum_add_distrib,← sum_add_distrib,← sum_sub_distrib]
  refine sum_congr rfl fun l hl => ?_
  have xa := ha l (mem_range.mp hl)
  have xb := hb l (mem_range.mp hl)
  rw [Int.toNat_of_nonneg (show 0 ≤ a l+2^50 by omega),
    Int.toNat_of_nonneg (show 0 ≤ b l+2^47 by omega)]
  ring

private theorem at_arr {α : Type} [Inhabited α] {j m : ℕ} (f : ℕ → α) (hj : j < m) :
    Radar.get (arr m f) j = f j := by simp [Radar.get,arr,Array.getD,hj]

theorem transpose_eq (A : Chart) (m s j : ℕ) (f : ℕ → Slope.Cell) (b : Bool) (hj : j < m) :
    let d := Roll.transposeRow m (Linear.tab s (fun l => (f l).a)) (Roll.transpose A s m)
    Linear.val (if b then d.2 else d.1) j =
      (∑ l ∈ range s, (f l).a * Linear.val (coord (beam A l) b) j)/S := by
  let x := Linear.tab s (fun l => (f l).a)
  let d := Roll.transposeRow m x (Roll.transpose A s m)
  have he : Linear.val (if b then d.2 else d.1) j =
      Roll.inner (Linear.split s radix x) (Linear.split s radix (Roll.col A s j b)) := by
    cases b <;> simp only [d,Bool.false_eq_true,if_false,if_true,Roll.transposeRow,
      Linear.val_tab _ hj,Roll.transpose,at_arr _ hj]
  change Linear.val (if b then d.2 else d.1) j = _
  rw [he,Roll.inner,Linear.exactDot_eq]
  congr 1
  refine sum_congr rfl fun l hl => ?_
  dsimp only [x]
  rw [Roll.col,Linear.val_tab _ (mem_range.mp hl),Linear.val_tab _ (mem_range.mp hl)]

theorem unbias_eq {M : ℕ → Cols.Pair} {f : ℕ → Slope.Cell} {s w total j : ℕ}
    (hM : Cols.Correct 91 rearData M) (hs : s ≤ rearData.size) (hu : s ≤ 11200)
    (hj : j < 91) (b : Bool)
    (ha : ∀ l < s, -(2^50) ≤ (f l).a ∧ (f l).a ≤ 2^50)
    (hw : Dense.digit 128 w j = ∑ l ∈ range s,
      ((f l).a + 2^50).toNat * (Linear.val (coord (beam rearData l) b) j + 2^47).toNat)
    (ht : total = ∑ l ∈ range s, ((f l).a + 2^50).toNat) :
    let d := Roll.transposeRow 91 (Linear.tab s (fun l => (f l).a)) (Roll.transpose rearData s 91)
    (unbias s w total (((M j).get b).take s).total j).val =
      Linear.val (if b then d.2 else d.1) j := by
  obtain ⟨u,hc,hv⟩ := (hM j hj b).take hs hu
  dsimp only at hv
  apply Eq.trans _ (transpose_eq rearData 91 s j f b hj).symm
  refine unbias_sum _ _ (fun l hl => (ha l hl).1) ?_ hw ht ?_
  · intro l hl
    have he := (hv l hl).2
    omega
  · rw [hc]
    simp only [Cols.encode]
    refine sum_congr rfl fun l hl => ?_
    rw [← (hv l (mem_range.mp hl)).2,Int.toNat_natCast]

#print axioms unbias_eq
end TrackSlope.Dual
