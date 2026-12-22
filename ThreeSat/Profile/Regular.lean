module
public import ThreeSat.Hardy.Pair
import all ThreeSat.Hardy.Pair
public import ThreeSat.Polarized.Balance
import all ThreeSat.Polarized.Balance
@[expose] public section


/-! The three geometric columns of the ordinary background, with
complex analytic bounds independent of the order. -/
open Set Filter Finset MeasureTheory Real
open scoped ComplexConjugate NNReal Classical Topology

namespace ThreeSat.Profile

open ThreeSat.Tree ThreeSat.Quadrature ThreeSat.Propagation

open ThreeSat.Stability Metric
noncomputable section

open ThreeSat.Hardy ThreeSat.Reference ThreeSat.Polarized


def normal (s A B : ℝ) (j : ℕ) :=
  A*B/Stability.norm (s*A) B * root B (s*A)^j

variable {s A B : ℝ} (hs : s ∈ Icc (0:ℝ) 1) (ha : A ∈ Ioc (0:ℝ) 1)
    (hb : B ∈ Ioc (0:ℝ) 1)
include hs ha hb

theorem norm_regular : 0 < Stability.norm (s*A) B := by
  have ht := mul_nonneg hs.1 ha.1.le
  unfold Stability.norm
  linarith only [mul_le_of_le_one_right ht hb.2,hb.1]

theorem normal_eq (j : ℕ) :
    row (root A B) (root B A) (1-s) j = normal s A B j := by
  have hn := norm_pos ha hb
  have hz := norm_regular hs ha hb
  have he : 1-root A B*(1-s) = Stability.norm (s*A) B/Stability.norm A B := by
    unfold root
    field_simp
    unfold Stability.norm; ring
  rw [row,ratio,free_eq ha hb,he,normal,root,root,norm_comm B A,norm_comm B (s*A)]
  congr 1
  · field_simp
  congr 1
  field_simp
  ring

omit ha hb hs

theorem inside {z : ℂ} (hz : z ∈ Hardy.inner) : z ∈ disc := ball_subset_closedBall hz

theorem norm_disc {z : ℂ} (hz : z ∈ disc) : ‖z‖ ≤ 2 := by
  rw [disc,mem_closedBall,dist_eq_norm] at hz
  linarith only [hz,norm_sub_norm_le z 1, norm_one (α:=ℂ)]

theorem col_bound {a b d : ℂ} (hd : d ≠ 0) (h : ‖a‖ ≤ 3*‖d‖)
    (k : ‖b‖ ≤ ‖d‖) (j : ℕ) : ‖a/d*(b/d)^j‖ ≤ 3 := by
  rw [norm_mul,norm_pow,norm_div,norm_div]
  have hw := norm_pos_iff.mpr hd
  refine (mul_le_of_le_one_right (by positivity) ?_).trans ((div_le_iff₀ hw).mpr h)
  exact pow_le_one₀ (by positivity) ((div_le_one hw).mpr k)

include hs hb in
theorem regular_left (j : ℕ) : OpenTest (fun x => normal s x B j) 3 := by
  let d (z : ℂ) := H B ((s:ℂ)*z)
  have hg (z : ℂ) (hz : z ∈ Hardy.inner) := disc_mul hs (inside hz)
  have hn (z : ℂ) (hz : z ∈ Hardy.inner) : d z ≠ 0 := H_ne hb (hg z hz)
  have hd : DifferentiableOn ℂ d Hardy.inner := by unfold d H; fun_prop
  refine ⟨by norm_num,fun z => z*(B:ℂ)/d z * ((B:ℂ)*(1-(s:ℂ)*z)/d z)^j,
    ((show DifferentiableOn ℂ (fun z : ℂ => z*(B:ℂ)) Hardy.inner by fun_prop).div hd hn).mul
      (((show DifferentiableOn ℂ (fun z : ℂ => (B:ℂ)*(1-(s:ℂ)*z)) Hardy.inner
        by fun_prop).div hd hn).pow _),fun z hz => ?_,fun x hx => ?_⟩
  · refine col_bound (hn _ hz) ?_ (less_H' hb (hg z hz)) j
    rw [norm_mul,Complex.norm_real,Real.norm_eq_abs,abs_of_pos hb.1]
    have hu : B ≤ ‖d z‖ := (H_re hb (hg z hz)).trans (Complex.re_le_norm _)
    exact (mul_le_mul (norm_disc (inside hz)) hu hb.1.le (by norm_num)).trans
      (mul_le_mul_of_nonneg_right (by norm_num) (norm_nonneg _))
  dsimp only [d]
  rw [← Complex.ofReal_mul s x,H_left,normal,root,norm_comm B (s*x)]
  push_cast; rfl

theorem nonzero_H {a : ℝ} {z : ℂ} (ha : a ∈ Icc (0:ℝ) 1) (hz : z ∈ Hardy.inner) :
    H a z ≠ 0 := by
  rcases ha.1.eq_or_lt with h|h
  · subst a
    simp only [H,Complex.ofReal_zero,sub_zero,one_mul,zero_add]
    intro he
    simp [Hardy.inner,he] at hz
  exact H_ne ⟨h,ha.2⟩ (inside hz)

theorem second_small {a : ℝ} {z : ℂ} (ha : a ∈ Icc (0:ℝ) 1) (hz : z ∈ Hardy.inner) :
    ‖z*(1-(a:ℂ))‖ ≤ ‖H a z‖ ∧ ‖z‖ ≤ 3*‖H a z‖ := by
  rcases ha.1.eq_or_lt with h|h
  · subst a
    simp [H]
    linarith [norm_nonneg z]
  have hw := less_H ⟨h,ha.2⟩ (inside hz)
  refine ⟨hw,?_⟩
  have hu := (H_re ⟨h,ha.2⟩ (inside hz)).trans (Complex.re_le_norm _)
  have he := norm_add_le (z*(1-(a:ℂ))) (z*(a:ℂ))
  rw [show z*(1-(a:ℂ))+z*a=z by ring,norm_mul z (a:ℂ),Complex.norm_real,Real.norm_eq_abs,
    abs_of_pos h] at he
  linarith only [he,hw,hu,mul_le_mul_of_nonneg_right (norm_disc (inside hz)) h.le]

include hs ha in
theorem regular_right (j : ℕ) : OpenTest (fun x => normal s A x j) 3 := by
  have ht : s*A ∈ Icc (0:ℝ) 1 :=
    ⟨mul_nonneg hs.1 ha.1.le,mul_le_one₀ hs.2 ha.1.le ha.2⟩
  let d := H (s*A)
  have hd : DifferentiableOn ℂ d Hardy.inner := by unfold d H; fun_prop
  have hn (z : ℂ) (hz : z ∈ Hardy.inner) : d z ≠ 0 := nonzero_H ht hz
  refine ⟨by norm_num,fun z => (A:ℂ)*z/d z * (z*(1-((s*A:ℝ):ℂ))/d z)^j,
    ((show DifferentiableOn ℂ (fun z : ℂ => (A:ℂ)*z) Hardy.inner by fun_prop).div hd hn).mul
      (((show DifferentiableOn ℂ (fun z : ℂ => z*(1-((s*A:ℝ):ℂ))) Hardy.inner
        by fun_prop).div hd hn).pow _),fun z hz => ?_,fun x hx => ?_⟩
  · refine col_bound (hn _ hz) ?_ (second_small ht hz).1 j
    rw [norm_mul,Complex.norm_real,Real.norm_eq_abs,abs_of_pos ha.1]
    exact (mul_le_of_le_one_left (norm_nonneg _) ha.2).trans (second_small ht hz).2
  dsimp only [d]
  rw [H_left,normal,root,norm_comm x (s*A)]
  push_cast; rfl

end
end ThreeSat.Profile
