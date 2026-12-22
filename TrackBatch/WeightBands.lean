module
public import TrackBatch.WeightRows
import all TrackBatch.WeightRows
public import TrackBatch.Lanes
import all TrackBatch.Lanes
@[expose] public section


/-! The only nonconstant prices in each of the first eight modes
lie on a segment of length at most 161. The remaining digits can be
constructed by a single geometric sum. -/
namespace TrackBatch.WeightRows
open ThreeSat ThreeSat.Discount Radix
set_option maxHeartbeats 150000
set_option maxRecDepth 8192

def fill (n v : Nat) : Data := ⟨Lanes.tiles 96 n v,Nat.mul n v⟩

theorem fill_eq (n v : Nat) : fill n v = packed false 96 n (fun _ => v) := by
  rw [fill,Lanes.tiles_eq]
  simp [packed]

def low (u : Nat) := Nat.sub 279 u
def high (u : Nat) := cheap 360 (Nat.sub 440 u)

theorem low_eq (u : Nat) : low u = 279-u := rfl
theorem high_eq (u : Nat) : high u = min 360 (440-u) := by
  change 360-(360-(440-u)) = _
  omega

def patch (u v : Nat) (f : Nat → Nat) :=
  let a := low u
  let b := high u
  let s := Nat.sub b a
  join false 96 b (Nat.sub 360 b)
    (join false 96 a s (fill a v) (chunks false 96 f 8 s a))
    (fill (Nat.sub 360 b) v)

def image (u v : Nat) (f : Nat → Nat) (j : Nat) :=
  if low u ≤ j ∧ j < high u then f j else v

theorem patch_eq {u : Nat} (hu : u < 360) (v : Nat) (f : Nat → Nat) :
    patch u v f = packed false 96 360 (image u v f) := by
  have ha : low u ≤ high u := by rw [low_eq,high_eq];omega
  have hb : high u ≤ 360 := by rw [high_eq];omega
  have hs : high u - low u < 2^8 := by rw [low_eq,high_eq];omega
  let g := image u v f
  have h₀ : packed false 96 (low u) g = fill (low u) v := by
    rw [fill_eq]
    exact packed_ext _ _ _ fun i hi => by simp [g,image,hi.not_ge]
  have h₁ : packed false 96 (high u - low u) (fun i => g (low u+i)) =
      chunks false 96 f 8 (high u-low u) (low u) := by
    rw [chunks_eq _ _ _ _ _ _ hs]
    exact packed_ext _ _ _ fun i hi => by
      simp only [g,image,if_pos (show low u ≤ low u+i ∧ low u+i < high u by omega)]
  have h₂ : packed false 96 (360-high u) (fun i => g (high u+i)) =
      fill (360-high u) v := by
    rw [fill_eq]
    exact packed_ext _ _ _ fun i _ => by
      simp only [g,image,if_neg (show ¬(low u ≤ high u+i ∧ high u+i < high u) by omega)]
  have h : packed false 96 (high u) g =
      join false 96 (low u) (high u-low u) (fill (low u) v)
        (chunks false 96 f 8 (high u-low u) (low u)) := by
    conv_lhs => rw [← Nat.add_sub_of_le ha, packed_add, h₀, h₁]
  change _ = packed false 96 360 g
  conv_rhs => rw [← Nat.add_sub_of_le hb, packed_add,h,h₂]
  rfl

def event (u j : Nat) :=
  let z := Nat.add 1 (Nat.add u j)
  Nat.mul 2 (Nat.add (Nat.sub z 360) (Nat.sub 360 z))

def surcharge (f : Caps) (n g v u j : Nat) :=
  let b := f n (event u j)
  cut (combine b (cheap g (Nat.add (Nat.div (Nat.mul b v) 65536) 1)))

def stripe (f : Caps) (v i m : Nat) :=
  let n := Nat.add (mode i) m
  let g := f (Nat.add m (bif Nat.beq (mode i) 0 then 0 else 1)) 0
  let r := cut (combine (f n 0) g)
  bif Nat.ble n 7 then patch (short i) r (surcharge f n g v (short i))
    else fill 360 r

theorem short_lt (i : Nat) : short i < 360 := by
  rw [short]
  cases Nat.ble 2880 i
  · exact Nat.mod_lt _ (by decide)
  · exact show 180 < 360 by decide

private theorem event_cond {u j : Nat} (hj : j < 360) :
    Nat.ble (event u j) 160 = true ↔ low u ≤ j ∧ j < high u := by
  rw [Nat.ble_eq,low_eq,high_eq]
  change 2*((1+(u+j)-360)+(360-(1+(u+j)))) ≤ 160 ↔ _
  omega

private theorem mode_line {m j : Nat} (hm : m < 8) (hj : j < 360) :
    mode (360*m+j) = m ∧ short (360*m+j) = j := by
  have hb : 360*m+j < 2880 := by omega
  have he : Nat.ble 2880 (360*m+j) = false := by simp [← Bool.not_eq_true,hb.not_ge]
  rw [mode,if_pos hb,short,he,cond_false]
  change (360*m+j)/360 = m ∧ (360*m+j)%360 = j
  omega

theorem stripe_eq {m : Nat} (hm : m < 8) (f : Caps) (v i : Nat) :
    stripe f v i m = packed false 96 360 (fun j => priceN f v i (360*m+j)) := by
  unfold stripe
  dsimp only
  cases h : Nat.ble (Nat.add (mode i) m) 7
  · rw [cond_false,fill_eq]
    apply packed_ext
    intro j hj
    simp only [priceN,fee,(mode_line hm hj).1,h,Bool.false_and,cond_false]
  · rw [cond_true,patch_eq (short_lt i)]
    apply packed_ext
    intro j hj
    have hg : dist i (360*m+j) = event (short i) j := by
      rw [dist,(mode_line hm hj).2]; rfl
    simp only [image,priceN,fee,(mode_line hm hj).1,h,Bool.true_and,hg]
    by_cases h' : low (short i) ≤ j ∧ j < high (short i)
    · rw [if_pos h',(event_cond hj).mpr h']
      rfl
    · have he : Nat.ble (event (short i) j) 160 = false := Bool.eq_false_iff.mpr
        fun t => h' ((event_cond hj).mp t)
      rw [if_neg h',he]
      rfl

def tailWord (f : Caps) (v i : Nat) := chunks false 96 (priceN f v i) 4 13 2880

def stripes (f : Caps) (v i k : Nat) :=
  Nat.rec (motive:=fun _ => Data) (tailWord f v i)
    (fun j rest => join false 96 360 (Nat.add 13 (Nat.mul 360 j))
      (stripe f v i (Nat.sub 7 j)) rest) k

theorem stripes_eq (f : Caps) (v i k : Nat) (hk : k ≤ 8) :
    stripes f v i k = packed false 96 (13+360*k) (fun j => priceN f v i (360*(8-k)+j)) := by
  induction k with
  | zero =>
    change tailWord f v i = packed false 96 13 (fun j => priceN f v i (2880+j))
    rw [tailWord,chunks_eq _ _ _ _ _ _ (by decide : 13 < 2^4)]
  | succ k ih =>
    change join false 96 360 (13+360*k) (stripe f v i (7-k)) (stripes f v i k) = _
    rw [stripe_eq (by omega),ih (by omega)]
    conv_rhs => rw [show 13+360*(k+1) = 360+(13+360*k) by omega, packed_add]
    rw [show 8-(k+1) = 7-k by omega]
    have hef : (fun j => priceN f v i (360*(8-k)+j)) =
        (fun j => priceN f v i (360*(7-k)+(360+j))) := by
      funext j
      rw [show 360*(8-k)+j = 360*(7-k)+(360+j) by omega]
    rw [hef]

theorem stripes_stored (f : Caps) (v i : Nat) :
    stripes f v i 8 = stored f v i := by
  rw [stripes_eq _ _ _ _ (by decide),stored,chunks_eq _ _ _ _ _ _ (by decide : G < 2^12)]
  rfl

def checkBand (f : Caps) (v i : Nat) (z : Data) :=
  let w := stripes f v i 8
  Nat.beq z.word w.word && Nat.beq z.total w.total

theorem band_ok (f : Caps) (v i : Nat) (z : Data) (hv : move (coord i) = v)
    (ok : checkBand f v i z = true) : RowSpec f i z := by
  apply row_ok _ v _ _ hv
  simpa only [checkRow,checkBand,stripes_stored] using ok

end TrackBatch.WeightRows
