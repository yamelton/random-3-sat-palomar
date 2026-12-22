module
public import TrackStair.Model
import all TrackStair.Model
public import TrackPower.TallyGen
import all TrackPower.TallyGen
@[expose] public section


namespace TrackStair
open ThreeSat Packet Radar Linear Cascade TrackPower TrackPower.Window TrackMidpoint TrackBatch TrackStability Finset
set_option maxHeartbeats 1500000
set_option maxRecDepth 8192
set_option exponentiation.threshold 1024
set_option Elab.async false


def crop (q n : ℕ) := q &&& ((1 <<< (32*n)) - 1)

def Each (b : Band) (F : Phase.Table) (n q i : ℕ) (x : Bag) : Prop :=
  Bag.Valid rearData (value b F i) 0 n x ∧ x.bad = 0 ∧ n ≤ b.s ∧ x.q = crop q n

def Span (b : Band) (F : Phase.Table) (m : Widths) (q : Words) (x : ℕ → Bag) (i n : ℕ) :=
  ∀ k, i ≤ k → k < i+n → Each b F (m k) (q k) k (x k)

theorem shrink {n s : ℕ} (h : n ≤ s) (f g : ℕ → ℤ)
    (he : ∀ i < s, g i = if i < n then f i else 0) :
    ∑ i ∈ range n, f i = ∑ i ∈ range s, g i := by
  refine Eq.trans ?_ (sum_subset (range_mono h) (f:=g) ?_)
  · refine sum_congr rfl fun i hi => ?_
    rw [he i ((mem_range.mp hi).trans_le h),if_pos (mem_range.mp hi)]
  · intro i hi hin
    rw [he i (mem_range.mp hi),if_neg (mt mem_range.mpr hin)]

theorem crop_digit (q n j : ℕ) (hj : j < n) :
    Dense.digit 32 (crop q n) j = Dense.digit 32 q j := by
  rw [Dense.digit_eq,Dense.digit_eq,crop,Nat.shiftLeft_eq,one_mul,
    Nat.and_two_pow_sub_one_eq_mod,pow_mul]
  have hdiv : (2^32:ℕ)^j * 2^32 ∣ (2^32:ℕ)^n := by
    rw [← pow_succ]
    exact pow_dvd_pow _ hj
  rw [← Nat.mod_mul_right_div_self, Nat.mod_mod_of_dvd _ hdiv,
    Nat.mod_mul_right_div_self]

variable {b : Band} {F : Phase.Table} {m : Widths} {q : Words} {x : ℕ → Bag}

theorem Span.at_row (h : Span b F m q x 0 b.r) {i : ℕ} (hi : i < b.r) :
    Each b F (m i) (q i) i (x i) := h i (by simp) (by simpa)

theorem Span.width (h : Span b F m q x 0 b.r) : ∀ i < b.r, m i ≤ b.s :=
  fun i hi => (h.at_row hi).2.2.1

def physical (b : Band) (F : Phase.Table) (m : Widths) (q : Words) (i : ℕ) :=
  Slope.group 91 b.s (data b F m q i) (Roll.transpose rearData b.s 91)

theorem result_eq (b : Band) (F : Phase.Table) (m : Widths) (q : Words) :
    result b F m q = Slope.answer frontData 166 91 b.r (arr b.r (physical b F m q)) := by
  rw [result,lengths.1,lengths.2]
  rfl

theorem Span.prices (h : Span b F m q x 0 b.r) (hw : Bounded b q) :
    PricesOK (result b F m q).prices b.r b.s (quoted q) := by
  intro i hi j hj
  rw [result_eq,Slope.answer,peek _ hi,peek _ hi,physical,Slope.group,val_tab _ hj,
    data_eq _ _ _ _ _ _ hj,cell]
  refine ⟨?_,hw i hi j hj⟩
  split
  · rename_i hlt
    obtain ⟨hv,hb,_,hq⟩ := h.at_row hi
    obtain ⟨_,ha⟩ := hv.acc
    have e := (ha.prices hb j hlt).1
    simp only [zero_add,Bag.extend,hq,crop_digit _ _ _ hlt] at e
    exact e
  · rfl

end TrackStair
