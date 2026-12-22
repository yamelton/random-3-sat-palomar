module
public import TrackPower.WindowAux
import all TrackPower.WindowAux
public import TrackStability.Arithmetic
import all TrackStability.Arithmetic
public import TrackMidpoint.Prefix
import all TrackMidpoint.Prefix
@[expose] public section


/-! Exact signed contractions for the forward and transpose maps.
Each packed vector retains the order, bias and total of its coordinates.
The proof of each inner product goes through the original exactDot. -/
namespace TrackPower.Window
open ThreeSat Packet Radar Linear TrackBatch TrackMidpoint TrackStability
set_option maxHeartbeats 1500000
set_option maxRecDepth 8192
set_option exponentiation.threshold 1024

abbrev Duet := Radix.Data × Radix.Data

def Wire {n : ℕ} (back : Bool) (k : ℕ) (u : Radix.Data) (t : Split n) : Prop :=
  ∃ x : Big, t = split n radix x ∧ Radix.Represents back 128 n (2^k) (2^(k+1)) u (val x)
def PairOK {n : ℕ} (back : Bool) (k : ℕ) (u : Duet) (t : Roll.Pair n) : Prop :=
  Wire back k u.1 t.1 ∧ Wire back k u.2 t.2

def Safe (n k l : ℕ) :=
  0 < n ∧ n*n*(2^(k+1)*2^(l+1)) < Radix.base 128

theorem safe (n : ℕ) (hn : 0 < n) (hu : n ≤ 11200) : Safe n 47 50 := by
  refine ⟨hn,lt_of_le_of_lt (Nat.mul_le_mul_right _ (Nat.mul_le_mul hu hu)) ?_⟩
  decide

theorem peek {α : Type} [Inhabited α] (f : ℕ → α) {n i : ℕ} (hi : i < n) :
    Radar.get (arr n f) i = f i := by
  simp [Radar.get,arr,Array.getD_eq_getD_getElem?,hi]

theorem wire_tab {back : Bool} {n k : ℕ} {u : Radix.Data} {f : ℕ → ℤ}
    (h : Radix.Represents back 128 n (2^k) (2^(k+1)) u f) :
    Wire back k u (split n radix (tab n f)) := by
  obtain ⟨g,he,hg⟩ := h
  exact ⟨_,rfl,g,he,fun i hi => by rw [val_tab f hi];exact hg i hi⟩

theorem bundle_at {F : Phase.Table} {c : Columns} (h : BundleOK F c)
    {j : ℕ} (hj : j < 91) :
    Wire true 54 (c j) (Radar.get (Roll.bundle 166 91 (Roll.first F)) j) := by
  rw [Roll.bundle,peek _ hj]
  exact wire_tab (h j hj)

def bars (q : PackedBeam) : Duet := (q.re,q.im)

theorem beam_at {n i : ℕ} {A : Chart} {p : PackedBeam} (hi : i < A.size)
    (h : Agreement n (beam A i) p) :
    PairOK false 47 (bars p) (Radar.get (prepare n A) i) := by
  have he : Radar.get (prepare n A) i =
      (split n radix (beam A i).re, split n radix (beam A i).im) := by
    rw [Radar.get,prepare,Array.getD_eq_getD_getElem?,Array.getElem?_map,
      Array.getElem?_eq_getElem hi,beam,Array.getD_eq_getD_getElem?,Array.getElem?_eq_getElem hi]
    rfl
  rw [he]
  exact ⟨⟨_,rfl,h.re⟩,⟨_,rfl,h.im⟩⟩

def takeCol (M : ℕ → Cols.Pair) (n i : ℕ) : Duet :=
  (((M i).re.take n).data false,((M i).im.take n).data false)

theorem cols_at {n m : ℕ} {A : Chart} {M : ℕ → Cols.Pair}
    (h : Cols.Correct n A M) (hm : m ≤ A.size) (hu : m ≤ 11200)
    {i : ℕ} (hi : i < n) :
    PairOK false 47 (takeCol M m i) (Radar.get (Roll.transpose A m n) i) := by
  rw [Roll.transpose,peek _ hi]
  exact ⟨⟨_,rfl,h.prefix hm hu hi false false⟩,⟨_,rfl,h.prefix hm hu hi true false⟩⟩

def prod (n k l : ℕ) (x y : Radix.Data) : Z :=
  ⟨Radix.pos 128 n (2^k) (2^l) x y,Radix.neg (2^k) (2^l) x y⟩

theorem prod_eq {n k l : ℕ} {x y : Radix.Data} {u v : Split n}
    (hw : Safe n k l) (hx : Wire false k x u) (hy : Wire true l y v) :
    (prod n k l x y).val = exactDot radix u v := by
  obtain ⟨a,rfl,ha⟩ := hx
  obtain ⟨b,rfl,hb⟩ := hy
  exact Radix.inner_exact radix hw.1 hw.2 ha hb

def divide (x : Z) := x.byNat 140737488355328
theorem val_divide (x : Z) : (divide x).val = x.val/S := by
  rw [divide,Z.val_byNat]
  rfl

def deltaProd (n : ℕ) (x y : Duet) :=
  (prod n 47 50 x.1 y.1).add (prod n 47 50 x.2 y.2).minus

theorem in_eq {n k l : ℕ} {x y : Radix.Data} {u v : Split n}
    (hw : Safe n k l) (hx : Wire false k x u) (hy : Wire true l y v) :
    (divide (prod n k l x y)).val = Roll.inner u v := by
  rw [val_divide,prod_eq hw hx hy];rfl

theorem commute {n k l : ℕ} {x y : Radix.Data} {u v : Split n}
    (hx : Wire false k x u) (hy : Wire true l y v) :
    exactDot radix u v = exactDot radix v u := by
  obtain ⟨_,rfl,_⟩ := hx
  obtain ⟨_,rfl,_⟩ := hy
  rw [Linear.exactDot_eq,Linear.exactDot_eq]
  exact Finset.sum_congr rfl fun _ _ => mul_comm _ _

theorem in_swap {n k l : ℕ} {x y : Radix.Data} {u v : Split n}
    (hw : Safe n k l) (hx : Wire false k x u) (hy : Wire true l y v) :
    (divide (prod n k l x y)).val = Roll.inner v u := by
  rw [in_eq hw hx hy,Roll.inner,Roll.inner,commute hx hy]

theorem outer_eq {n : ℕ} {x y : Duet} {u v : Roll.Pair n} (hw : Safe n 47 50)
    (hx : PairOK false 47 x u) (hy : PairOK true 50 y v) :
    (divide (deltaProd n x y)).val = Roll.outer u v := by
  rw [val_divide,deltaProd,Z.val_add,Z.val_minus,prod_eq hw hx.1 hy.1,prod_eq hw hx.2 hy.2,
    ← sub_eq_add_neg]
  rfl

theorem outer_swap {n : ℕ} {x y : Duet} {u v : Roll.Pair n} (hw : Safe n 47 50)
    (hx : PairOK false 47 x u) (hy : PairOK true 50 y v) :
    (divide (deltaProd n x y)).val = Roll.outer v u := by
  rw [outer_eq hw hx hy,Roll.outer,Roll.outer]
  rw [commute hx.1 hy.1,commute hx.2 hy.2]

end TrackPower.Window
