module
public import Gap.Matrix
import all Gap.Matrix
public import TrackMidpoint.Move21
import all TrackMidpoint.Move21
@[expose] public section


/-! The changed displacement affects the price, the multiplication by
the price matrix, and hence the paired products. The original slice
error and final entry error lemmas are unchanged. -/
open MeasureTheory Set Real Finset Filter ThreeSat.Stability ThreeSat.Info
open scoped ComplexConjugate NNReal Classical Topology
noncomputable section

namespace Bypass21.Replay
open ThreeSat

open ThreeSat.Tree ThreeSat.Thin ThreeSat.Extremum ThreeSat.Mellin

open ThreeSat.Polarized

open ThreeSat.Coordinate ThreeSat.Analytic
open Complex (I)

open ThreeSat.Hardy ThreeSat.Reference ThreeSat.Quadrature Metric

open ThreeSat.Enclosure
set_option exponentiation.threshold 1024

open ThreeSat.Mesh ThreeSat.Blind

open ThreeSat.Discount ThreeSat.Weights ThreeSat.Enclosure

open ThreeSat.Spectrum (Densities)


open ThreeSat.Batch (sumAbs vec S Tracks tolRow bil bil_bound scaled parts radix mult
  sides orders entries slice chart size_arr lookup_map testSide test_entry Ready
  track_slice total cov pass cross cross_ok main all portion atPoint select
  readU entry_error signs tol)
set_option maxHeartbeats 600000
set_option maxRecDepth 8192

def W (i j : ℕ) := Discount.real (Discount.price Discount.tab Bypass21.moves i j)
def Safe := ∀ i < G, ∀ j < G, |W i j| ≤ 2
def applyW (f : ℕ → ℝ) (i : ℕ) := ∑ j ∈ range G, W i j * f j

theorem bounded (hw : Safe) (f : ℕ → ℝ) {i : ℕ} (hi : i < G) :
    |applyW f i| ≤ 2*sumAbs f := by
  rw [applyW,sumAbs,mul_sum]
  exact (abs_sum_le_sum_abs _ _).trans (sum_le_sum fun j hj => by
    rw [abs_mul]
    exact mul_le_mul_of_nonneg_right (hw i hi j (mem_range.mp hj)) (abs_nonneg _))

def packed : Batch.Packed :=
  Phase.arr G fun i => Linear.row G fun j => Discount.price Discount.tab Bypass21.moves i j

theorem weighted (v : Linear.Big) {i : ℕ} (hi : i < G) :
    applyW (vec v) i =
      (↑(Linear.dot (Phase.lookup packed i) (Linear.pack G v)):ℝ) /
        ((Discount.unit:ℝ)*S) := by
  rw [applyW,Linear.dot_eq,packed,Phase.get _ hi,Int.cast_sum,sum_div]
  refine sum_congr rfl fun j hj => ?_
  rw [Linear.row_val _ (mem_range.mp hj),W,Discount.real,vec,Batch.value,Int.cast_mul,div_mul_div_comm]
  rfl

theorem round_dot (v : Linear.Big) {i : ℕ} (hi : i < G) :
    |applyW (vec v) i-vec (mult packed v) i| ≤ 1/(S:ℝ) := by
  rw [weighted v hi,vec,mult,Linear.val_tab _ hi,Batch.value,← div_div,← sub_div,abs_div,abs_of_pos Batch.s_pos]
  generalize Linear.dot _ _ = a
  apply div_le_div_of_nonneg_right _ Batch.s_pos.le
  have hh := floor_bounds a (show 0<Discount.unit by decide)
  have he := (le_div_iff₀ Discount.unit_pos).mpr hh.1
  have ht := (div_le_iff₀ Discount.unit_pos).mpr hh.2
  rw [abs_le]
  constructor <;> linarith only [he,ht]

theorem tracks_mult {v : Linear.Big} {f : ℕ → ℝ} (h : Tracks v f)
    (hw : Safe) {i : ℕ} (hi : i < G) :
    |applyW f i-vec (Batch.mult packed v) i| ≤ 5/10^10 := by
  have he := (bounded hw (fun j => f j-vec v j) hi).trans
    (mul_le_mul_of_nonneg_left h.close (by norm_num))
  simp only [applyW,mul_sub,sum_sub_distrib] at he
  refine (abs_sub_le _ (applyW (vec v) i) _).trans ((add_le_add he
    (round_dot v hi)).trans ?_)
  norm_num [tolRow,S]

def pair (f g : ℕ → ℝ) := bil f (applyW g)
def amount (v w : Linear.Big) :=
  Linear.exactDot radix (parts v) (parts (mult packed w))

theorem amount_eq (v w : Linear.Big) :
    scaled (amount v w) = bil (vec v) (vec (mult packed w)) := by
  simp only [scaled,amount,parts,Linear.exactDot_eq,bil,vec,Batch.value,Int.cast_sum,
    Int.cast_mul,div_mul_div_comm,sum_div]

theorem pair_error {v w : Linear.Big} {f g : ℕ → ℝ} (h : Tracks v f)
    (k : Tracks w g) (hw : Safe) :
    |pair f g - scaled (amount v w)| ≤ 3/10^9 := by
  have he := bil_bound (f:=fun i => f i-vec v i) (g:=applyW g)
    (fun i hi => bounded hw g hi)
  have ht := bil_bound (f:=vec v) (g:=fun i => applyW g i - vec (mult packed w) i)
    (fun i hi => tracks_mult k hw hi)
  have hn : 0 ≤ sumAbs g := sum_nonneg fun _ _ => abs_nonneg _
  have hs : tolRow * (2*(3:ℝ)) + 2*(5/10^10) ≤ 3/10^9 := by norm_num [tolRow]
  rw [pair,amount_eq]
  simp only [bil,sub_mul,sum_sub_distrib] at he
  simp only [bil,mul_sub,sum_sub_distrib] at ht
  refine (abs_sub_le _ (bil (vec v) (applyW g)) _).trans ((add_le_add he ht).trans ?_)
  apply le_trans _ hs
  exact add_le_add (mul_le_mul h.close (mul_le_mul_of_nonneg_left k.total (by norm_num))
    (mul_nonneg (by norm_num) hn) (by norm_num [tolRow]))
    (mul_le_mul_of_nonneg_right h.size (by norm_num))

theorem W_nn (i j : ℕ) : 0 ≤ W i j := div_nonneg
  (by unfold Discount.price Discount.reduce; exact_mod_cast le_max_left _ _) Discount.unit_pos.le

def selectPart (a : Bool) (x : Batch.Slice) :=
  if a then parts x.data else parts (mult packed x.data)
def store (a b c : Bool) :=
  (sides a b c).map fun r => r.map (selectPart a)
variable {a b c : Bool} {m n : ℕ}

theorem store_entry (hm : m < orders a) (hn : n < orders a) :
    Phase.lookup (Phase.lookup (store a b c) m) n =
      selectPart a (slice (chart a) b c m n) := by
  rw [store,lookup_map (i:=m) (T:=sides a b c) (by rwa [sides,entries,size_arr]),
    sides,entries,Phase.get _ hm,lookup_map (i:=n) (by rwa [size_arr]),Phase.get _ hn]

def truePair (A : Densities) (b c : Bool) (p q : Batch.Entry) :=
  pair (total A true b c p.1 q.1) (total A false b c p.2 q.2)

theorem cov_ok {A : Densities} (ha : Canonical A) (hw : Safe) (hb : testSide true b c = true)
    (hc : testSide false b c = true) {p q : Batch.Entry} (hp : Ready p) (hq : Ready q) :
    |truePair A b c p q - scaled (cov (store true b c) (store false b c) p q)| ≤ 3/10^9 := by
  rw [cov,store_entry hp.1 hq.1,store_entry hp.2 hq.2]
  exact pair_error (track_slice ha hp.1 hq.1 (test_entry hb hp.1 hq.1))
    (track_slice ha hp.2 hq.2 (test_entry hc hp.2 hq.2)) hw

def run (L : Batch.Support) (b c : Bool) := pass packed L (chart true) (chart false) b c

theorem run_eq (L : Batch.Support) :
    run L b c = (testSide true b c && testSide false b c, cross (store true b c) (store false b c) L) := by
  rfl

theorem run_ok {A : Densities} (ha : Canonical A) (hw : Safe) {L : Batch.Support}
    {i j : ℕ} (hi : i < L.size) (hj : j < L.size)
    (hp : Ready (Phase.lookup L i)) (hq : Ready (Phase.lookup L j))
    (hu : (run L b c).1 = true) :
    |truePair A b c (Phase.lookup L i) (Phase.lookup L j) -
      scaled (Batch.get (run L b c).2 i j)| ≤ 3/10^9 := by
  rw [run_eq] at hu ⊢
  simp only [Bool.and_eq_true] at hu
  rw [cross_ok hi hj]
  exact cov_ok ha hw hu.1 hu.2 hp hq

def signed (A : Densities) (p q : Batch.Entry) :=
  truePair A false false p q - truePair A false true p q -
  truePair A true false p q + truePair A true true p q

def form (A : Densities) (L : Batch.Support) (a : Array ℤ) (i j : ℕ) :=
  main (Phase.lookup L i).1 (Phase.lookup a i) (Phase.lookup a j)
    (signed A (Phase.lookup L i) (Phase.lookup L j)) i j

theorem separate (f g : Pick → ℝ) :
    pair (fun i => ((block i).map f).sum) (fun j => ((block j).map g).sum) =
      ∑ u ∈ all, ∑ v ∈ all, W u.1 v.1 * (f u.2 * g v.2) := by
  simp only [pair,bil,applyW,all,Finset.sum_sigma]
  refine sum_congr rfl fun i hi => ?_
  rw [sum_comm (t:=range G),mul_sum,← List.sum_toFinset f (Batch.unique (mem_range.mp hi))]
  refine sum_congr rfl fun j hj => ?_
  rw [← List.sum_toFinset g (Batch.unique (mem_range.mp hj)),mul_left_comm,sum_mul_sum]
  simp only [mul_sum]

open ThreeSat.Binomial

def mass (A : Densities) (u v : Batch.Sample) := s A 20 u.2 * t A 20 v.2 * W u.1 v.1

def xy (A : Densities) (b c : Bool) (p q : Batch.Entry) (u v : Batch.Sample) :=
  W u.1 v.1 * (portion A true b c p.1 q.1 u.2 * portion A false b c p.2 q.2 v.2)

theorem true_eq (A : Densities) (b c : Bool) (p q : Batch.Entry) :
    truePair A b c p q = ∑ u ∈ all, ∑ v ∈ all, xy A b c p q u v :=
  separate _ _

theorem signed_eq (A : Densities) (p q : Batch.Entry) :
    signed A p q = ∑ u ∈ all, ∑ v ∈ all, mass A u v * (atPoint p u v * atPoint q u v) := by
  simp only [signed,true_eq,← sum_sub_distrib,← sum_add_distrib]
  refine sum_congr rfl fun u _ => sum_congr rfl fun v _ => ?_
  simp only [xy,portion,select,basis,mass,massAt,atPoint,unitCol,Binomial.col,
    Complex.mul_re,Nat.cast_ofNat,Bool.false_eq_true,if_false,if_true]
  ring

def slack := 3*Linear.norm/1000

theorem swap (A : Densities) (b c : Bool) (p q : Batch.Entry) :
    truePair A b c p q = truePair A c b q p := by
  have he (a : Bool) (m n : ℕ) : total A a b c m n = total A a c b n m := by
    funext i
    unfold Batch.total
    refine congrArg List.sum ?_
    apply List.map_congr_left
    intro t _
    unfold portion
    ring
  simp only [truePair, he]

/-! Only the upper triangles of the two like-parity products and one
of the mixed-parity products are needed. Symmetry is used on the
unrounded real form, before applying the entry error bound. -/
def entry (L : Batch.Support) (a : Array Int) (X Y T : Batch.Numbers) (i j : Nat) :=
  Batch.entry (Phase.lookup L i).1 (Phase.lookup a i) (Phase.lookup a j)
    (Batch.get X (min i j) (max i j) - Batch.get Y i j - Batch.get Y j i +
      Batch.get T (min i j) (max i j)) i j

def check (L : Batch.Support) (a : Array Int) (X Y T : Bool × Batch.Numbers) :=
  X.1 && Y.1 && T.1 &&
    Linear.check L.size (entry L a X.2 Y.2 T.2) slack tol

private theorem corner {A : Densities} (ha : Canonical A) (hw : Safe) {L : Batch.Support}
    {i j : ℕ} (hi : i < L.size) (hj : j < L.size)
    (hp : Ready (Phase.lookup L i)) (hq : Ready (Phase.lookup L j))
    (hu : (run L b b).1 = true) :
    |truePair A b b (Phase.lookup L i) (Phase.lookup L j) -
      scaled (Batch.get (run L b b).2 (min i j) (max i j))| ≤ 3/10^9 := by
  rcases le_total i j with h|h
  · rw [min_eq_left h,max_eq_right h]
    exact run_ok ha hw hi hj hp hq hu
  rw [min_eq_right h,max_eq_left h,swap]
  exact run_ok ha hw hj hi hq hp hu

theorem strict_result {A : Densities} (ha : Canonical A) (hw : Safe)
    {L : Batch.Support} {a : Array ℤ} (h : check L a (run L false false) (run L false true)
      (run L true true) = true)
    (hr : ∀ i < L.size, Ready (Phase.lookup L i))
    (hu : ∀ i < L.size, |readU (Phase.lookup a i)| ≤ 9)
    (hn : L.size = 384) (y : Linear.Vec) :
    (1/1000)*Linear.len L.size y ≤ Linear.quad L.size (form A L a) y := by
  simp only [check,Bool.and_eq_true] at h
  obtain ⟨⟨⟨h₁,h₂⟩,h₄⟩,hc⟩ := h
  refine Linear.strict_verified (r:=3/10^6) hc ?_ ?_ y
  · intro i hi j hj
    refine entry_error _ _ _ _ _ _ (hu _ hi) (hu _ hj) ?_
    have h₃ := run_ok ha hw hj hi (hr _ hj) (hr _ hi) h₂
    rw [swap] at h₃
    exact signs (corner ha hw hi hj (hr _ hi) (hr _ hj) h₁)
      (run_ok ha hw hi hj (hr _ hi) (hr _ hj) h₂) h₃
      (corner ha hw hi hj (hr _ hi) (hr _ hj) h₄)
  rw [hn]
  norm_num [slack,tol,Linear.norm]

#print axioms strict_result
end Bypass21.Replay
