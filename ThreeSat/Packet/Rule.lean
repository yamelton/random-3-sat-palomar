module
public import SatPacket
import all SatPacket
public import ThreeSat.Packet.Analytic
import all ThreeSat.Packet.Analytic
public import ThreeSat.Enclosure.Exp
import all ThreeSat.Enclosure.Exp
@[expose] public section


/-! Positive weights represented by their square roots. The second
functional at the same nodes uses a further positive multiplier. -/
open Set Filter Finset Real Metric
open scoped Classical Topology
noncomputable section

namespace ThreeSat.Packet

open ThreeSat.Stencil ThreeSat.Enclosure
open scoped ComplexConjugate
set_option exponentiation.threshold 1024

def deg (N : Nodes) (i : ℕ) := (read N i).degree
def s (N : Nodes) (i : ℕ) := ((read N i).coeff:ℝ) / prec
def amp (N : Nodes) (i : ℕ) := ((read N i).angle:ℝ) / prec

def base (a : Bool) (n : ℕ) (y : ℝ) := if a then y^n-y else y^n
def w (N : Nodes) (i : ℕ) := s N i^2
def coef (N : Nodes) (b : Bool) (i : ℕ) := if b then w N i * amp N i else w N i

def rule (a : Bool) (N : Nodes) (b : Bool) (y : ℝ) :=
  ∑ i ∈ range N.size, coef N b i * base a (deg N i) y

def mode (a : Bool) (x : ℝ) := if a then (1:ℝ) else exp (-x)*exp (-x)
def factor (a b : Bool) (x : ℝ) :=
  if a then (1:ℝ) else if b then mode a x else mode a x * exp (-x)
def desired (a b : Bool) (x : ℝ) :=
  if a then
    if b then (exp (-x)-exp (-x*(2/3)))*3 else -(x*exp (-x))
  else
    if b then exp (-x*(3/2)) else exp (-x)*exp (-x)
def deviation (a : Bool) (N : Nodes) (b : Bool) (x : ℝ) :=
  factor a b x * rule a N b (1-exp (-x)) - desired a b x

theorem prec_pos : 0 < prec := by norm_num [prec]
theorem prec_pos' : 0 < (prec:ℝ) := by exact_mod_cast prec_pos

variable {N : Nodes} {a : Bool} {i : ℕ}

theorem shape_ok (hf : shape a N = true) :
    0 < N.size ∧ N.size ≤ 200 ∧ ∀ i < N.size,
    (if a then 2 else 0) ≤ deg N i ∧ deg N i ≤ 2^61 ∧
    0 < s N i ∧ s N i ≤ (if a then 1 else 4000) ∧
    0 < amp N i ∧ amp N i ≤ (if a then 10^6 else 2) := by
  simp only [shape,rangeAll,List.all_eq_true,List.mem_range,decide_eq_true_eq,Bool.and_eq_true] at hf
  refine ⟨hf.1.1,hf.1.2,fun i hi => ?_⟩
  obtain ⟨hd,hh,hc,hu,ha,hv⟩ := hf.2 i hi
  refine ⟨hd,hh,div_pos (by exact_mod_cast hc) prec_pos',?_,
    div_pos (by exact_mod_cast ha) prec_pos',?_⟩
  · rw [s,div_le_iff₀ prec_pos']
    cases a <;> simp only [Bool.false_eq_true,if_false,if_true] at hu ⊢ <;> exact_mod_cast hu
  · rw [amp,div_le_iff₀ prec_pos']
    cases a <;> simp only [Bool.false_eq_true,if_false,if_true] at hv ⊢ <;> exact_mod_cast hv

theorem s_pos (hf : shape a N = true) (hi : i < N.size) :
    0 < s N i := ((shape_ok hf).2.2 i hi).2.2.1

theorem amp_pos (hf : shape a N = true) (hi : i < N.size) :
    0 < amp N i := ((shape_ok hf).2.2 i hi).2.2.2.2.1

theorem coef_mem (hf : shape a N = true) (hi : i < N.size) (b : Bool) :
    coef N b i ∈ Ioc (0:ℝ) (10^8) := by
  obtain ⟨_,_,hs,hu,ha,hv⟩ := (shape_ok hf).2.2 i hi
  have hh := pow_le_pow_left₀ hs.le hu 2
  unfold coef w
  constructor
  · split <;> positivity
  have hg := mul_le_mul hh hv ha.le (sq_nonneg _)
  cases a <;> cases b <;> simp only [Bool.false_eq_true,if_false,if_true] at hg hh ⊢ <;> linarith

theorem scale_ok (N : Nodes) (i : ℕ) : Holds (read N i).scale (s N i) :=
  rat _ prec_pos

theorem amp_ok (N : Nodes) (i : ℕ) : Holds (read N i).factor (amp N i) :=
  rat _ prec_pos

theorem base_ok {Y : Box} {y : ℝ} (hy : Holds Y y) (a : Bool) (N : Nodes) (i : ℕ) :
    Holds ((read N i).power a Y) (base a (deg N i) y) := by
  cases a
  · exact hy.pow _
  · exact (hy.pow _).sub hy

theorem collect_ok {n : ℕ} {f : ℕ → Box} {g : ℕ → ℝ}
    (h : ∀ i < n, Holds (f i) (g i)) :
    Holds (collect n f) (∑ i ∈ range n, g i) := by
  induction n with
  | zero => simpa [collect] using! Enclosure.zero
  | succ n ih =>
    rw [collect,Array.range_succ,Array.foldl_append,sum_range_succ]
    exact (ih (fun _ hi => h _ (Nat.lt_succ_of_lt hi))).add (h n (Nat.lt_succ_self _))

theorem get_map {α β : Type*} {A : Array α} {i : ℕ} (hi : i < A.size) (f : α → β) (p q) :
    (A.map f).getD i q = f (A.getD i p) := by
  simp only [Array.getD_eq_getD_getElem?,Array.getElem?_map,Array.getElem?_eq_getElem hi]
  rfl

end ThreeSat.Packet
