module
public import SatSignal
import all SatSignal
public import ThreeSat.Packet.Domain
import all ThreeSat.Packet.Domain
public import ThreeSat.Linear.Split
import all ThreeSat.Linear.Split
@[expose] public section


/-! Interpretation of the real and imaginary parts of the proposed
matrices. No structural properties of the decoder are needed. -/
open Set Filter Finset Real Metric
open scoped Classical Topology
noncomputable section

namespace ThreeSat.Radar

open ThreeSat.Stencil ThreeSat.Enclosure ThreeSat.Packet ThreeSat.Linear
open scoped ComplexConjugate
set_option exponentiation.threshold 1024

def eta (p : Beam) : ℝ := (p.wt:ℝ) / W
def part (q : Big) (i : ℕ) := (val q i:ℝ)/S
def matrix (p : Beam) (i : ℕ) : ℂ := ⟨part p.re i,part p.im i⟩
def power (a : Bool) (p : Beam) := if a then p.key.1+1 else p.key.1+3
def exponent (a : Bool) (p : Beam) : ℂ :=
  ⟨power a p / (2:ℝ),(1+2*(p.key.2:ℝ))/28⟩
def response (a : Bool) (p : Beam) (x : ℝ) :=
  Complex.exp (-(x:ℂ)*exponent a p) - if a then (exp (-x):ℂ) else 0
def input (a : Bool) (L : Nodes) (i : ℕ) (y : ℝ) := s L i * base a (deg L i) y
def model (a : Bool) (L : Nodes) (p : Beam) (y : ℝ) :=
  ∑ i ∈ range L.size, matrix p i * input a L i y
def diff (a : Bool) (L : Nodes) (p : Beam) (x : ℝ) :=
  model a L p (1-exp (-x)) * mode a x - eta p * response a p x

theorem S_pos : 0 < (S:ℝ) := by norm_num [S]
theorem W_pos : 0 < (W:ℝ) := by norm_num [W]
theorem unit_pos : 0 < (unit:ℝ) := by norm_num [unit]

variable {n : ℕ} {p : Beam} {A : Chart} {i : ℕ}

theorem fit (h : ready n A = true) (hi : i < A.size) : fits n (beam A i) = true := by
  simp only [ready,Bool.and_eq_true,rangeAll,List.all_eq_true,List.mem_range] at h
  exact h.2 i hi

theorem size_bound (h : ready n A = true) : A.size ≤ 12000 := by
  simp only [ready,Bool.and_eq_true,decide_eq_true_eq] at h; exact h.1

theorem fits_ok (h : fits n p = true) :
    p.key.1 ≤ 40 ∧ |1+2*p.key.2| ≤ 364 ∧ eta p ∈ Ioc (0:ℝ) 5 ∧
    (stats p.re n).1 ≤ 16*S ∧ (stats p.im n).1 ≤ 16*S := by
  unfold fits at h
  have h := of_decide_eq_true h
  simp only [mag,← abs_eq_max_neg] at h
  obtain ⟨hj,hk,hv,hu,hr,hi⟩ := h
  exact ⟨hj,hk,⟨div_pos (by exact_mod_cast hv) W_pos,
    (div_le_iff₀ W_pos).mpr (by exact_mod_cast hu)⟩,hr,hi⟩

theorem eta_range (h : fits n p = true) : eta p ∈ Ioc (0:ℝ) 5 := (fits_ok h).2.2.1

theorem part_limit {q : Big} (h : (stats q n).1 ≤ 16*S) :
    ∑ i ∈ range n, |part q i| ≤ 16 := by
  simp only [part,abs_div,abs_of_pos S_pos,← sum_div]
  rw [div_le_iff₀ S_pos]
  rw [sum_stats] at h; exact_mod_cast h

theorem mat_limit (h : fits n p = true) :
    ∑ i ∈ range n, ‖matrix p i‖ ≤ 32 := by
  obtain ⟨_,_,_,hr,hi⟩ := fits_ok h
  refine (sum_le_sum fun i (_ : i ∈ range n) => Complex.norm_le_abs_re_add_abs_im
    (matrix p i)).trans ?_
  rw [sum_add_distrib]
  exact (add_le_add (part_limit hr) (part_limit hi)).trans (by norm_num)

theorem power_bound (a : Bool) (h : fits n p = true) :
    power a p ≤ 43 := by
  have hh := (fits_ok h).1
  unfold power; split <;> omega

theorem exp_bound (a : Bool) (h : fits n p = true) :
    (exponent a p).re ∈ Icc (1/2:ℝ) 22 ∧ |(exponent a p).im| ≤ 13 := by
  have hp := power_bound a h
  have hv : 1 ≤ power a p := by unfold power; split <;> omega
  have hh : |1+2*(p.key.2:ℝ)| ≤ 364 := by exact_mod_cast (fits_ok h).2.1
  simp only [exponent,abs_div,abs_of_pos (show (0:ℝ)<28 by norm_num)]
  exact ⟨⟨by linarith only [show (1:ℝ) ≤ power a p by exact_mod_cast hv],
    by linarith only [show (power a p:ℝ) ≤ 43 by exact_mod_cast hp]⟩,by linarith only [hh]⟩

theorem arr_lookup {α : Type} [Inhabited α] {i n : ℕ} (f : ℕ → α) (hi : i < n) :
    get (arr n f) i = f i := by simp [get,arr,Array.getD,hi]

theorem total_eq (n : ℕ) (f : ℕ → ℤ) :
    total n f = ∑ i ∈ range n, f i := by
  induction n with
  | zero => simp [total]; rfl
  | succ n ih =>
    rw [total,Array.range_succ,Array.foldl_append,sum_range_succ,← ih]; rfl

end ThreeSat.Radar
