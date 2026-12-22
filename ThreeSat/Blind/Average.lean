module
public import ThreeSat.Extremum.Limit
import all ThreeSat.Extremum.Limit
@[expose] public section


/-! A finite average of interpolated laws and its exponential moments. -/
open MeasureTheory Set Real Finset Filter ThreeSat.Stability ThreeSat.Info
open scoped NNReal Classical Topology
noncomputable section

namespace ThreeSat.Blind

open ThreeSat.Tree ThreeSat.Thin ThreeSat.Extremum


theorem inv_ok (n : ℕ) : 1 / ((n:ℝ)+2) ∈ Icc (0:ℝ) 1 :=
  ⟨by positivity, (div_le_one (by positivity)).mpr (by linarith [(Nat.cast_nonneg (α := ℝ) n)])⟩

def avg (S : ℕ → Experiment) : ℕ → Experiment
  | 0 => S 0
  | n+1 => blend (avg S n) (S (n+1)) (inv_ok n)

variable {S : ℕ → Experiment} {ν : Measure Msg}

theorem avg_prior (hs : ∀ i, (S i).prior = ν) (n : ℕ) : (avg S n).prior = ν := by
  induction n with
  | zero => exact hs 0
  | succ n ih => rw [avg,blend_prior (ih.trans (hs _).symm),ih]

theorem avg_cal (hs : ∀ i, (S i).prior = ν) (hc : ∀ i, (S i).Calibrated) (n : ℕ) :
    (avg S n).Calibrated := by
  induction n with
  | zero => exact hc 0
  | succ n ih => exact blend_cal ih (hc _) ((avg_prior hs n).trans (hs _).symm) _

theorem flip_line (u v : Array2) (t : ℝ) (i j : ℕ) :
    Info.flip (line u v t) i j =
      (1-t)*Info.flip u i j + t*Info.flip v i j := by
  simp only [Info.flip,Upper.row,line,mul_add,sum_add_distrib,mul_sum,mul_left_comm]

theorem avg_flip (S : ℕ → Experiment) (i j n : ℕ) :
    ((n:ℝ)+1)*Info.flip (avg S n).c i j = ∑ k ∈ range (n+1), Info.flip (S k).c i j := by
  induction n with
  | zero => simp [avg]
  | succ n ih =>
    rw [avg,blend_c,flip_line,sum_range_succ,← ih]
    push_cast
    rw [show (n:ℝ)+1+1=n+2 by ring]
    field_simp
    ring

def mesh (n k : ℕ) := min ((k:ℝ)/((n:ℝ)+1)) 1
theorem mesh_ok (n k : ℕ) : mesh n k ∈ Icc (0:ℝ) 1 :=
  ⟨le_min (by positivity) zero_le_one,min_le_right _ _⟩
theorem mesh_eq (n : ℕ) {k : ℕ} (hk : k ∈ range (n+1)) :
    mesh n k = (k:ℝ)/((n:ℝ)+1) := by
  apply min_eq_left
  apply (div_le_one (by positivity)).mpr
  exact_mod_cast (Finset.mem_range.mp hk).le

theorem exponential_sum (n : ℕ) (u v : ℝ) :
    (Real.exp ((v-u)/((n:ℝ)+1))-1) *
      ∑ k ∈ range (n+1), Real.exp ((1-mesh n k)*u+mesh n k*v) =
        Real.exp v - Real.exp u := by
  let f (k : ℕ) := Real.exp (u+(k:ℝ)*((v-u)/((n:ℝ)+1)))
  have he (k : ℕ) (hk : k ∈ range (n+1)) :
      (Real.exp ((v-u)/((n:ℝ)+1))-1)*Real.exp ((1-mesh n k)*u+mesh n k*v)
        = f (k+1)-f k := by
    rw [mesh_eq n hk,sub_mul,one_mul,← Real.exp_add]
    unfold f
    push_cast
    congr 2 <;> ring
  rw [mul_sum,sum_congr rfl he,sum_range_sub f]
  unfold f
  push_cast
  rw [mul_div_cancel₀ _ (by positivity : (n:ℝ)+1 ≠ 0)]
  simp

theorem exponential_limit (d : ℝ) :
    Tendsto (fun n : ℕ => (Real.exp (d/((n:ℝ)+1))-1)*((n:ℝ)+1)) atTop (𝓝 d) := by
  have he := ((hasDerivAt_id' (0:ℝ)).const_mul d).exp
  simp only [mul_zero,Real.exp_zero,one_mul,mul_one] at he
  have hn' : Tendsto (fun n : ℕ => (n:ℝ)+1) atTop atTop :=
    tendsto_atTop_mono (f := fun n : ℕ => (n:ℝ))
      (fun _ => le_add_of_nonneg_right zero_le_one) tendsto_natCast_atTop_atTop
  have hn : Tendsto (fun n : ℕ => ((n:ℝ)+1)⁻¹) atTop (𝓝[≠] (0:ℝ)) :=
    tendsto_nhdsWithin_iff.mpr ⟨hn'.inv_tendsto_atTop,
      Eventually.of_forall fun _ => by simp only [Set.mem_compl_iff,Set.mem_singleton_iff]; positivity⟩
  have ht := (hasDerivAt_iff_tendsto_slope.mp he).comp hn
  refine ht.congr' (Eventually.of_forall fun n => ?_)
  simp only [Function.comp_apply,slope_def_field,sub_zero,mul_zero,Real.exp_zero,div_eq_mul_inv,
    inv_inv]

end ThreeSat.Blind
