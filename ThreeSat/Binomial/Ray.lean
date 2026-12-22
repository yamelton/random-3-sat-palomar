module
public import ThreeSat.Binomial.Bridge
import all ThreeSat.Binomial.Bridge
public import ThreeSat.Binomial.Tail
import all ThreeSat.Binomial.Tail
@[expose] public section


/-! Recover the columns by successively subtracting the first term
of the Taylor series. -/
open MeasureTheory Set Real Finset Filter ThreeSat.Stability ThreeSat.Info
open scoped ComplexConjugate NNReal Classical Topology
noncomputable section

namespace ThreeSat.Binomial

open ThreeSat.Tree ThreeSat.Thin ThreeSat.Extremum ThreeSat.Blind

open ThreeSat.Mellin

open MeasureTheory.Measure

theorem count_eval {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E] [CompleteSpace E]
    {f : ℕ → E} (h : Integrable f count) :
    (∫ i, f i ∂count) = ∑' i, f i := by
  simp only [integral_countable h,Measure.real,count_singleton,ENNReal.toReal_one,one_smul]

theorem good_bound {f : ℕ → ℂ} {g : ℕ → ℝ} {a : ℝ} (hg : HasSum g a)
    (h : ∀ i, ‖f i‖^2 ≤ g i) : Good count f ∧ size count f ≤ a := by
  have hs : Summable (fun i => ‖f i‖^2) :=
    Summable.of_nonneg_of_le (fun _ => sq_nonneg _) h hg.summable
  have hi : Integrable (fun i => ‖f i‖^2) count := integrable_count_iff.mpr hs.norm
  exact ⟨⟨measurable_of_countable _,hi⟩,by rw [size,count_eval hi]; exact hasSum_le h hs.hasSum hg⟩

def ray (w : ℕ → ℝ) (n : ℕ) (y : ℝ) (i : ℕ) : ℂ :=
  if n ≤ i then w i*(y:ℂ)^(i-n) else 0
def slot (w : ℕ → ℝ) (n i : ℕ) : ℂ := if n=i then w i else 0

theorem ray_step (w : ℕ → ℝ) (n : ℕ) {y : ℝ} (hy : y ∈ Ioo (0:ℝ) 1) (i : ℕ) :
    (y:ℂ)⁻¹*(ray w n y i-slot w n i) = ray w (n+1) y i := by
  rcases lt_trichotomy n i with h|h|h
  · have hh : n+1 ≤ i := h
    simp only [ray,slot,if_pos h.le,if_pos hh,if_neg h.ne,sub_zero,
      show i-n=i-(n+1)+1 by omega,pow_succ]
    have hn := Complex.ofReal_ne_zero.mpr hy.1.ne'
    field_simp
  · subst i; simp [ray,slot]
  · simp [ray,slot,h.not_gt,if_neg h.ne',if_neg h.not_ge,if_neg (show ¬n+1 ≤ i by omega)]

theorem ray_lim (w : ℕ → ℝ) (n i : ℕ) :
    Tendsto (fun j => ray w n (t j) i) atTop (𝓝 (slot w n i)) := by
  rcases lt_trichotomy n i with h|h|h
  · have hl := ((Complex.continuous_ofReal.continuousAt.tendsto.comp t_lim).pow
      (i-n)).const_mul (w i:ℂ)
    simpa [ray,slot,h.le,h.ne,zero_pow (show i-n≠0 by omega),Function.comp_def] using hl
  · subst i; simp [ray,slot]
  · simp [ray,slot,h.not_ge,h.ne']

theorem ray_bound {w : ℕ → ℝ} (hw : ∀ i, (w i)^2 ≤ 1) (n j : ℕ) :
    size count (ray w n (t j)) ≤ 2^n*(1-(1/2:ℝ))⁻¹ := by
  refine (good_bound ((hasSum_geometric_of_lt_one (r := (1/2:ℝ)) (by norm_num)
    (by norm_num)).mul_left (2^n)) ?_).2
  intro i
  rw [ray]
  split
  next h =>
    rw [norm_mul,mul_pow,Complex.norm_real,Real.norm_eq_abs,sq_abs,norm_pow,
      Complex.norm_real,Real.norm_eq_abs,abs_of_pos (t_mem j).1]
    have ht : (t j)^2 ≤ 1/2 := by nlinarith only [t_small j,(t_mem j).1]
    rw [← pow_mul,mul_comm (i-n),pow_mul]
    refine (mul_le_of_le_one_left (by positivity) (hw _)).trans
      ((pow_le_pow_left₀ (sq_nonneg _) ht _).trans_eq ?_)
    conv_rhs => rhs; rw [← Nat.sub_add_cancel h,pow_add]
    rw [mul_left_comm,← mul_pow]; norm_num
  next => rw [norm_zero]; simp

theorem extract {S J : Type} [MeasurableSpace S] {A : Bridge S J}
    {w : ℕ → ℝ} {z : S → ℂ} {m : ℕ}
    (hw : ∀ i, (w i)^2 ≤ 1) (hz : Measurable z)
    (h : ∀ j, A.Rep (fun s => rem (z s) m (t j)) (ray w 0 (t j))) (n : ℕ) :
    A.Rep (fun s => coeff (z s) (n+m)) (slot w n) := by
  have hx (k : ℕ) (hk : ∀ j, A.Rep (fun s => rem (z s) (k+m) (t j)) (ray w k (t j))) :
      A.Rep (fun s => coeff (z s) (k+m)) (slot w k) :=
    Bridge.Rep.limit hk (ray_bound hw k) ((coeff_m _).comp hz)
      (fun s => rem_lim _ _) (ray_lim w k)
  apply hx
  induction n with
  | zero => simpa only [zero_add] using h
  | succ n ih =>
    intro j
    have hh := ((ih j).sub (hx n ih)).scale (t j:ℂ)⁻¹
    simp_rw [rem_step _ _ (t_mem j),funext (ray_step w n (t_mem j)),
      show n+m+1=n+1+m by omega] at hh
    exact hh
end ThreeSat.Binomial
