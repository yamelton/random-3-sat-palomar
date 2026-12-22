module
public import ThreeSat.Info.Observation
import all ThreeSat.Info.Observation
@[expose] public section


/-! Mixed moments lie between the two extremal refinements. -/

open MeasureTheory Set Real ThreeSat.Stability ThreeSat.Tree
noncomputable section

namespace ThreeSat.Info

theorem tangent {u v : ℝ} (hu : 0 ≤ u) (hv : 0 ≤ v) (n : ℕ) :
    u^(n+1) + (n+1:ℝ)*(v*u^n - u^(n+1)) ≤ v^(n+1) := by
  induction n with
  | zero => simp
  | succ n ih =>
    have h := mul_le_mul_of_nonneg_left ih hv
    have hh := mul_nonneg (show 0 ≤ (n+1:ℝ)*u^n by positivity) (sq_nonneg (v-u))
    push_cast
    simp only [pow_succ] at h ⊢
    linarith only [h,hh]

def coefficient (m : ℕ × ℕ) (p : Point) := fee (X p) m.1 * x p ^ m.2
def diagonal (m : ℕ × ℕ) (p : Point) := fee (x p) m.1 * x p ^ m.2

theorem coefficient_pos (m : ℕ × ℕ) (p : Point) : 0 ≤ coefficient m p :=
  mul_nonneg (fee_nonneg (Xr p) _) (pow_nonneg (xr p).1 _)

theorem diagonal_pos (m : ℕ × ℕ) (p : Point) : 0 ≤ diagonal m p :=
  mul_nonneg (fee_nonneg (Ico_subset_Icc_self (xr p)) _) (pow_nonneg (xr p).1 _)

theorem expansion {y : ℝ} (hy : y ∈ Icc (0:ℝ) 1) (p : Point) :
    HasSum (fun m : ℕ × ℕ => fee y m.1 * x p^m.2) (ent y * xGap p) := by
  have hx := hasSum_geometric_of_lt_one (xr p).1 (xr p).2
  exact (ent_sum hy).mul hx ((ent_sum hy).summable.mul_of_nonneg hx.summable
    (fee_nonneg hy) (fun _ => pow_nonneg (xr p).1 _))

theorem diagonal_sum (p : Point) : HasSum (fun m => diagonal m p) (surprise p) := by
  have he := expansion (Ico_subset_Icc_self (xr p)) p
  have hs : ent (x p) * xGap p = surprise p := by
    unfold ent xGap surprise
    field_simp [(xp p).ne']
  rwa [hs] at he

namespace Experiment
variable (E : Experiment)

theorem c_upper (n l : ℕ) : E.c (n+1) l ≤ E.c 1 l := by
  apply (E.c_mean _ _).mono (E.c_mean _ _)
  intro p
  exact mul_le_mul_of_nonneg_right
    (pow_le_pow_of_le_one (Xr p).1 (Xr p).2 (by omega)) (pow_nonneg (xr p).1 _)

theorem c_lower (h : E.Calibrated) (n l : ℕ) : E.b (n+1+l) ≤ E.c (n+1) l := by
  have he := E.b_mean (n+1+l)
  have hi := he.add (((E.c_mean 1 (n+l)).sub he).scale (n+1))
  have hu : ∀ p : Point, x p ^ (n+1+l) + (n+1:ℝ)*
      (mixed 1 (n+l) p - x p ^ (n+1+l)) ≤ mixed (n+1) l p := by
    intro p
    have ha := mul_le_mul_of_nonneg_right (tangent (xr p).1 (Xr p).1 n)
      (pow_nonneg (xr p).1 l)
    rw [mixed,mixed,pow_one,pow_add _ n l,pow_add _ (n+1) l]
    linarith only [ha]
  have hb := hi.mono (E.c_mean _ _) hu
  rw [h,show n+l+1 = n+1+l by omega,sub_self,mul_zero,add_zero] at hb
  exact hb

def remaining (m : ℕ × ℕ) := weight m.1 * (E.c 1 m.2 - E.c (m.1+2) m.2)
def whole (m : ℕ × ℕ) := weight m.1 * (E.b (1+m.2) - E.b (m.1+2+m.2))

theorem remaining_mean (m : ℕ × ℕ) : Mean E.law (coefficient m) (E.remaining m) := by
  refine (((E.c_mean 1 m.2).sub (E.c_mean (m.1+2) m.2)).scale (weight m.1)).congr ?_
  intro p
  unfold mixed coefficient fee
  ring

theorem whole_mean (m : ℕ × ℕ) : Mean E.law (diagonal m) (E.whole m) := by
  refine (((E.b_mean (1+m.2)).sub (E.b_mean (m.1+2+m.2))).scale (weight m.1)).congr ?_
  intro p
  rw [pow_add,pow_one,pow_add _ (m.1+2)]
  unfold diagonal fee
  ring

theorem loss_series : HasSum E.remaining E.loss :=
  positive_sum E.remaining_mean coefficient_pos E.loss_mean.integrable
    (fun p => expansion (Xr p) p)

theorem base_series : HasSum E.whole E.base :=
  positive_sum E.whole_mean diagonal_pos E.base_mean.integrable diagonal_sum

theorem remaining_bounds (h : E.Calibrated) (m : ℕ × ℕ) :
    E.remaining m ∈ Icc (0:ℝ) (E.whole m) := by
  refine ⟨(E.remaining_mean m).nonneg (coefficient_pos m),?_⟩
  rw [remaining,whole,h,add_comm 1 m.2]
  exact mul_le_mul_of_nonneg_left (sub_le_sub_left (E.c_lower h (m.1+1) m.2) _)
    (weight_pos _).le

theorem gain_bounds (h : E.Calibrated) : E.gain ∈ Icc (0:ℝ) E.base := by
  rw [gain_eq]
  exact ⟨sub_nonneg.mpr (hasSum_le (fun m => (E.remaining_bounds h m).2)
    E.loss_series E.base_series),sub_le_self _ E.loss_pos⟩

end Experiment
end ThreeSat.Info
