module
public import ThreeSat.Packet.Rule
import all ThreeSat.Packet.Rule
@[expose] public section


/-! Interpretation of the finite kernel checks at the sample points. -/
open Set Filter Finset Real Metric
open scoped Classical Topology
noncomputable section

namespace ThreeSat.Packet

open ThreeSat.Stencil ThreeSat.Enclosure
open scoped ComplexConjugate
set_option exponentiation.threshold 1024

theorem offset_ok (b : Bool) (k : ℕ) : Holds (offset b k) (grid b k) := by
  cases b
  · have hh := rat ((k:ℤ)-31) (show (0:ℤ)<240 by decide)
    push_cast at hh
    exact hh
  · have hh := one.add (rat ((k:ℤ)-31) (show (0:ℤ)<120 by decide))
    push_cast at hh
    exact hh

theorem limit_le (a : Bool) : limit a ≤ 56 := by cases a <;> decide

theorem grid_bound {b : Bool} {k : ℕ} {a : Bool} (hk : k < count (limit a) b) :
    |grid b k| ≤ 60 := by
  have hh := limit_le a
  cases b
  · have hw : (k:ℝ) < 304 := by exact_mod_cast (show k < 304 from hk)
    rw [grid,if_neg (by decide),abs_le]
    constructor <;> linarith [Nat.cast_nonneg (α:=ℝ) k]
  · have hu : k < limit a*120+64 := hk
    have hw : (k:ℝ) < 6784 := by exact_mod_cast (show k < 6784 by omega)
    rw [grid,if_pos rfl,abs_le]
    constructor <;> linarith [Nat.cast_nonneg (α:=ℝ) k]

variable {N : Nodes} {a : Bool} {x : ℝ} {Y : Box}

theorem read_ok {y : ℝ} (hy : Holds Y y) (a : Bool) (N : Nodes) (i : ℕ) :
    Holds (readTerm a (read N i) Y).1 (coef N false i * base a (deg N i) y) ∧
    Holds (readTerm a (read N i) Y).2 (coef N true i * base a (deg N i) y) := by
  have h := ((scale_ok N i).mul (scale_ok N i)).mul (base_ok hy a N i)
  rw [← sq] at h
  refine ⟨h,?_⟩
  rw [coef,if_pos rfl,mul_right_comm]
  exact h.mul (amp_ok N i)

theorem measured {y : ℝ} (hy : Holds Y y) (a : Bool) (N : Nodes) :
    let V := N.map fun m => readTerm a m Y
    Holds (collect N.size fun i => (V.getD i default).1) (rule a N false y) ∧
    Holds (collect N.size fun i => (V.getD i default).2) (rule a N true y) := by
  dsimp only [rule]
  constructor <;> refine collect_ok fun i hi => ?_ <;> rw [get_map hi _ default]
  · exact (read_ok hy a N i).1
  · exact (read_ok hy a N i).2

theorem values_ok (hx : Holds Y x) (hb : |x| ≤ 60) (a : Bool) (N : Nodes) :
    Holds (values a N Y).1 (deviation a N false x) ∧
    Holds (values a N Y).2 (deviation a N true x) := by
  have h := hx.neg.exp (by rw [abs_neg]; linarith)
  obtain ⟨hc,hh⟩ := measured (one.sub h) a N
  have ht := h.mul h
  cases a
  · have he := ((hx.neg.scale 3).div (d:=2) (by decide))
    push_cast at he
    rw [div_eq_mul_inv,mul_assoc,← div_eq_mul_inv] at he
    exact ⟨((ht.mul h).mul hc).sub ht, (ht.mul hh).sub (he.exp (by
      rw [abs_mul,abs_neg,abs_of_pos (by norm_num : (0:ℝ)<3/2)]; linarith))⟩
  · have he := ((hx.neg.scale 2).div (d:=3) (by decide))
    push_cast at he
    rw [div_eq_mul_inv,mul_assoc,← div_eq_mul_inv] at he
    have hk := (h.sub (he.exp (by
      rw [abs_mul,abs_neg,abs_of_pos (by norm_num : (0:ℝ)<2/3)]; linarith))).scale 3
    push_cast at hk
    simp only [deviation,factor,if_true,one_mul,desired,Bool.false_eq_true,if_false,sub_neg_eq_add]
    exact ⟨hc.add (hx.mul h),hh.sub hk⟩

theorem tiny {y : ℝ} {b : Box} (h : Holds b y) {m n : ℤ} (hn : 0 < n)
    (hu : b.size*n ≤ m*D) : |y| ≤ (m:ℝ)/n := by
  have hv : (0:ℝ) < n := by exact_mod_cast hn
  have he := h.bound
  rw [abs_mul,abs_of_pos dpos] at he
  rw [le_div_iff₀ hv]
  apply le_of_mul_le_mul_right _ dpos
  rw [mul_right_comm]
  exact (mul_le_mul_of_nonneg_right he hv.le).trans (by exact_mod_cast hu)

theorem allX_ok {f : Bool → ℕ → Bool} (h : allX a f = true)
    (b k) (hk : k < count (limit a) b) : f b k = true := by
  simp only [allX,rangeAll,List.all_eq_true,List.mem_range,Bool.and_eq_true] at h
  cases b
  · exact h.1 _ hk
  · exact h.2 _ hk

def tol (a b : Bool) : ℝ :=
  if b then 2/10^12 else (if a then 4 else 2)/10^13

theorem test (h : pass a N = true) (b : Bool) :
    OnGrid (limit a) fun u => |deviation a N b u| ≤ tol a b := by
  intro r k hk
  have hw := allX_ok (a:=a) (f:=fun r k =>
    let t := values a N (offset r k)
    decide (t.1.size*10^13 ≤ (if a then 4 else 2)*D ∧ t.2.size*10^12 ≤ 2*D)) h r k hk
  simp only [decide_eq_true_eq] at hw
  obtain ⟨hu,hv⟩ := values_ok (offset_ok r k) (grid_bound hk) a N
  cases b
  · have hh := tiny hu (n:=10^13) (m:=if a then 4 else 2) (by decide) hw.1
    norm_num [tol] at hh ⊢; exact hh
  · have hh := tiny hv (n:=10^12) (m:=2) (by decide) hw.2
    norm_num [tol] at hh ⊢; exact hh

end ThreeSat.Packet
