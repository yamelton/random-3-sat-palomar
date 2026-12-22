module
public import ThreeSat.Quadrature.Analytic
import all ThreeSat.Quadrature.Analytic
@[expose] public section


/-! A recursive bound on a signed measure acting on an analytic test.
After extracting the constant coefficient we multiply each weight by
its centered coordinate. The accumulated cost of rounding down is
included at each recursion. -/
open Set Filter Finset MeasureTheory Real
open scoped NNReal Classical Topology

namespace ThreeSat.Quadrature

open ThreeSat.Tree


noncomputable section

def coord (x : ℝ) := (4*x-3)/3
def cell := Icc (1/2:ℝ) 1

structure Local (f : ℝ → ℝ) (M : ℝ) : Prop where
  pos : 0 ≤ M
  expansion : ∃ c : ℕ → ℝ, (∀ n, |c n| ≤ M) ∧
    ∀ x ∈ cell, HasSum (fun n => c n * coord x ^ n) (f x)

theorem coord_le {x : ℝ} (hx : x ∈ cell) : |coord x| ≤ 1/3 := by
  rw [coord,abs_le]
  constructor <;> linarith only [hx.1,hx.2]

theorem Test.localize {f : ℝ → ℝ} {M : ℝ} (h : Test f M) : Local f M := by
  obtain ⟨F,hd,hb,he⟩ := h.ext
  let g (z : ℂ) := (3/4:ℂ)*(1+z)
  have hg : MapsTo g (Metric.closedBall 0 1) disc := by
    intro z hz
    have hu : 1+z ∈ disc := by
      simpa only [disc,Metric.mem_closedBall,dist_eq_norm,add_sub_cancel_left,sub_zero] using hz
    simpa [g] using disc_mul (show (3:ℝ)/4 ∈ Icc (0:ℝ) 1 by constructor <;> norm_num) hu
  obtain ⟨c,hc,hs⟩ := power_expansion (hd.comp (show DifferentiableOn ℂ g _ by
    unfold g; fun_prop) hg) (fun z hz => hb _ (hg hz))
  refine ⟨h.pos,c,hc,fun x hx => ?_⟩
  have hh := hs (coord x) ((coord_le hx).trans_lt (by norm_num))
  rw [Function.comp_apply, show g (coord x) = (x:ℂ) by unfold g coord; push_cast; ring,
    he x ⟨by linarith only [hx.1],hx.2⟩,Complex.ofReal_re] at hh
  exact hh

variable {f : ℝ → ℝ} {M : ℝ}

theorem Local.bound (h : Local f M) {x : ℝ} (hx : x ∈ cell) : |f x| ≤ 2*M := by
  obtain ⟨c,hc,hs⟩ := h.expansion
  have ht := (hasSum_geometric_of_lt_one (by norm_num : (0:ℝ) ≤ 1/3)
    (by norm_num)).mul_left M
  rw [← Real.norm_eq_abs]
  refine ((hs x hx).norm_le_of_bounded ht (fun n => ?_)).trans (by
    linarith only [h.pos])
  rw [Real.norm_eq_abs,abs_mul,abs_pow]
  exact mul_le_mul (hc _) (pow_le_pow_left₀ (abs_nonneg _) (coord_le hx) _)
    (by positivity) h.pos

theorem Local.extract (h : Local f M) :
    ∃ (a : ℝ) (g : ℝ → ℝ), |a| ≤ M ∧ Local g M ∧ ∀ x ∈ cell, f x = a+coord x*g x := by
  obtain ⟨c,hc,hs⟩ := h.expansion
  let g (x : ℝ) := ∑' n : ℕ, c (n+1)*coord x^n
  have hg (x) (hx : x ∈ cell) : HasSum (fun n : ℕ => c (n+1)*coord x^n) (g x) := by
    have ht := (hasSum_geometric_of_lt_one (by norm_num : (0:ℝ) ≤ 1/3)
      (by norm_num)).mul_left M
    apply Summable.hasSum
    refine ht.summable.of_norm_bounded fun n => ?_
    rw [Real.norm_eq_abs,abs_mul,abs_pow]
    exact mul_le_mul (hc _) (pow_le_pow_left₀ (abs_nonneg _) (coord_le hx) _)
      (by positivity) h.pos
  refine ⟨c 0,g,hc 0,⟨h.pos,fun n => c (n+1),fun _ => hc _,hg⟩,?_⟩
  intro x hx
  have hh := (hasSum_nat_add_iff' 1).mpr (hs x hx)
  rw [sum_range_one,pow_zero,mul_one] at hh
  exact sub_eq_iff_eq_add'.mp (hh.unique (((hg x hx).mul_left (coord x)).congr_fun
    fun n => by rw [pow_succ]; ring))

end
end ThreeSat.Quadrature

