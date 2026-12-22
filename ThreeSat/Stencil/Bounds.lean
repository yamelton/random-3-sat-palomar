module
public import ThreeSat.Stencil.Patch
import all ThreeSat.Stencil.Patch
@[expose] public section


/-! The same lattice controls every row. Errors in complex Euclidean
norm can be certified at once, independently of the number of powers. -/
open Set Filter Finset Real Metric
open scoped Classical Topology
noncomputable section

namespace ThreeSat.Stencil

open ThreeSat.Quadrature
set_option exponentiation.threshold 1024

structure Admits (f : ℝ → ℂ) : Prop where
  extension : ∃ F : ℂ → ℂ, Differentiable ℂ F ∧ (∀ p : Patch, ∀ z ∈ closedBall (0:ℂ) 1,
    ‖F (p.atC z)‖ ≤ B) ∧ (∀ x : ℝ, F x = f x)

variable {T : ℕ} {u δ : ℝ}

theorem Admits.re {f : ℝ → ℂ} (h : Admits f) (p : Patch) :
    Model (fun x => (f (p.atR x)).re) := by
  obtain ⟨F,hd,hb,hr⟩ := h.extension
  exact ⟨F ∘ p.atC,(hd.comp p.regular).differentiableOn,hb p,
    fun x => by rw [Function.comp_apply,p.real,hr]⟩

theorem Admits.im {f : ℝ → ℂ} (h : Admits f) (p : Patch) :
    Model (fun x => (f (p.atR x)).im) := by
  obtain ⟨F,hd,hb,hr⟩ := h.extension
  refine ⟨fun z => F (p.atC z)*(-Complex.I),((hd.comp p.regular).mul_const _).differentiableOn,
    fun z hz => ?_,fun x => ?_⟩
  · simpa only [norm_mul,norm_neg,Complex.norm_I,mul_one] using hb p z hz
  · dsimp only; rw [p.real,hr]; simp [Complex.mul_re]

theorem scalar {f : ℝ → ℝ} (h : Admits fun x => (f x:ℂ)) (hd : 0 ≤ δ)
    (hs : OnGrid T fun x => |f x| ≤ δ) (hu : u ∈ Icc (0:ℝ) T) :
    |f u| ≤ 6*δ+7*ε := by
  obtain ⟨p,x,hx,rfl,hc⟩ := cover hu
  refine (h.re p).scalar hx (fun i hi => ?_) hd
  obtain ⟨b,k,hk,e⟩ := hc i hi
  rw [← e]; exact hs b k hk

theorem complex {α : Type*} {s : Finset α} {g : α → ℝ → ℂ}
    (h : ∀ j ∈ s, Admits (g j))
    (hf : OnGrid T fun u => ∑ j ∈ s, ‖g j u‖^2 ≤ δ^2) (hu : u ∈ Icc (0:ℝ) T) :
    ∑ j ∈ s, ‖g j u‖^2 ≤ 72*δ^2 + s.card*(196*ε^2) := by
  obtain ⟨p,x,hx,rfl,hc⟩ := cover hu
  have hw (j) (hj : j ∈ s) : ‖g j (p.atR x)‖^2 ≤
      12*(∑ i ∈ range size, |row x i| * ‖g j (p.atR (loc i))‖^2) + 196*ε^2 := by
    simp only [Complex.sq_norm,Complex.normSq_apply,← sq,mul_add,sum_add_distrib]
    linarith only [((h j hj).re p).square hx, ((h j hj).im p).square hx]
  have hg (i) (hi : i ∈ range size) :
      ∑ j ∈ s, ‖g j (p.atR (loc i))‖^2 ≤ δ^2 := by
    obtain ⟨b,k,hk,e⟩ := hc i hi
    rw [← e]; exact hf b k hk
  apply (sum_le_sum hw).trans
  rw [sum_add_distrib,← mul_sum,sum_comm,sum_const,nsmul_eq_mul]
  apply add_le_add_right
  simp only [← mul_sum]
  have ha := (sum_le_sum fun i hi => mul_le_mul_of_nonneg_left (hg i hi)
    (abs_nonneg (row x i))).trans_eq (sum_mul _ _ _).symm
  have hp := ha.trans (mul_le_mul_of_nonneg_right (bound hx) (sq_nonneg _))
  linarith only [hp]

end ThreeSat.Stencil
