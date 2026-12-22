module
public import ThreeSat.Radar.Sample
import all ThreeSat.Radar.Sample
@[expose] public section


/-! Complex-vector interpolation of the matrix residual. -/
open Set Filter Finset Real Metric
open scoped Classical Topology
noncomputable section

namespace ThreeSat.Radar

open ThreeSat.Stencil ThreeSat.Enclosure ThreeSat.Packet ThreeSat.Linear
open scoped ComplexConjugate
set_option exponentiation.threshold 1024

variable {p : Beam} {L : Nodes} {a : Bool} {A : Chart} {x : ℝ}

theorem matrix_smooth (h : shape a L = true) (hp : fits L.size p = true) :
    Smooth (fun x => model a L p (1-exp (-x))) (32*8000) := by
  have he (i) (hi : i ∈ range L.size) :
      Smooth (fun x => matrix p i * input a L i (1-exp (-x))) (‖matrix p i‖*8000) := by
    have hu := (shape_ok h).2.2 i (mem_range.mp hi)
    have hw : Smooth (fun x => ((input a L i (1-exp (-x))):ℂ)) 8000 := by
      simp only [input,Complex.ofReal_mul]
      refine ((Smooth.basic a (deg L i)).scale (s L i)).mono ?_
      rw [Complex.norm_real,Real.norm_eq_abs,abs_of_pos hu.2.2.1]
      have hv : s L i ≤ 4000 := hu.2.2.2.1.trans (by split <;> norm_num)
      linarith
    exact hw.scale _
  refine (Smooth.sum (range L.size) (v:=fun i x => matrix p i * input a L i (1-exp (-x)))
    (m:=fun i => ‖matrix p i‖*8000) he).mono ?_
  rw [← sum_mul]
  exact mul_le_mul_of_nonneg_right (mat_limit hp) (by norm_num)

theorem response_smooth (a : Bool) {n : ℕ} (hp : fits n p = true) :
    Smooth (response a p) (10^12) := by
  obtain ⟨⟨hl,hu⟩,hv⟩ := exp_bound a hp
  have hw := Smooth.wave (b:=exponent a p) (m:=24) (by linarith) (by linarith)
  have he : Smooth (fun x : ℝ => if a then (exp (-x):ℂ) else 0) 9 := by
    cases a
    · exact (Smooth.const 0).mono (by norm_num)
    · exact Smooth.negExp
  refine (hw.sub he).mono ?_
  have hi := pow_le_pow_left₀ (exp_pos 1).le (show exp 1 ≤ 3 by linarith [Real.exp_one_lt_d9]) 24
  rw [← exp_nat_mul] at hi
  norm_num at hi; linarith

theorem row_smooth (h : shape a L = true) (hp : fits L.size p = true) :
    Admits (diff a L p) := by
  have hi := ((matrix_smooth h hp).mul (Smooth.mode_smooth a)).sub
    ((response_smooth a hp).scale (eta p))
  apply hi.done
  rw [Complex.norm_real,Real.norm_eq_abs,abs_of_pos (eta_range hp).1]
  unfold B; linarith only [(eta_range hp).2]

def err (a : Bool) : ℝ := if a then 6/10^9 else 3/10^10

theorem interior (h : shape a L = true) (hr : ready L.size A = true)
    (ht : run a L A = true) (hx : x ∈ Icc (0:ℝ) (limit a)) :
    ∑ i ∈ range A.size, ‖diff a L (beam A i) x‖^2 ≤ err a ^ 2 := by
  have hw := Stencil.complex (g:=fun i => diff a L (beam A i))
    (fun _ hi => row_smooth h (fit hr (mem_range.mp hi))) (samples hr ht) hx
  rw [card_range] at hw
  refine hw.trans ?_
  have he : (A.size:ℝ) ≤ 12000 := by exact_mod_cast size_bound hr
  cases a <;> norm_num [err,goal,cutoff,ε] <;> linarith only [he]

end ThreeSat.Radar

