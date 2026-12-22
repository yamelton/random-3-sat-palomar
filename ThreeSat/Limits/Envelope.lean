module
public import ThreeSat.Binary.Criterion
import all ThreeSat.Binary.Criterion
public import ThreeSat.Info.Series
import all ThreeSat.Info.Series
@[expose] public section


/-! Termwise limits of positive expansions dominated by another
expansion with convergent total mass. -/
open MeasureTheory Filter Finset ThreeSat.Discrete Real ThreeSat.Network
open scoped Classical Topology NNReal
noncomputable section

namespace ThreeSat.Limits

variable {Ω Γ : Type} [MeasurableSpace Ω] [MeasurableSpace Γ]
   {P : ℕ → Law Ω} {μ : Measure Ω}


variable {ι : Type} {a b : ℕ → ι → ℝ} {u v : ℕ → ℝ}
  {c d : ι → ℝ} {x y : ℝ}

theorem eventual_lower (nu : ∀ n i, 0 ≤ a n i) (hs : ∀ n, HasSum (a n) (u n))
    (hk : ∀ i, Tendsto (fun n => a n i) atTop (𝓝 (c i)))
    (hx : HasSum c x) {t : ℝ} (ht : t < x) : ∀ᶠ n in atTop, t < u n := by
  obtain ⟨s,h⟩ := (hx.eventually (lt_mem_nhds ht)).exists
  have he : Tendsto (fun n => ∑ i ∈ s, a n i) atTop (𝓝 (∑ i ∈ s, c i)) :=
    tendsto_finset_sum s fun i _ => hk i
  exact (he.eventually (lt_mem_nhds h)).mono fun n hn =>
    lt_of_lt_of_le hn (sum_le_hasSum s (fun i _ => nu n i) (hs n))

theorem envelope_limit (nu : ∀ n i, 0 ≤ a n i) (hl : ∀ n i, a n i ≤ b n i)
    (hu : ∀ n, HasSum (a n) (u n)) (hv : ∀ n, HasSum (b n) (v n))
    (hc : ∀ i, Tendsto (fun n => a n i) atTop (𝓝 (c i)))
    (hd : ∀ i, Tendsto (fun n => b n i) atTop (𝓝 (d i)))
    (hx : HasSum c x) (hy : HasSum d y) (ht : Tendsto v atTop (𝓝 y)) :
    Tendsto u atTop (𝓝 x) := by
  refine tendsto_order.mpr ⟨fun _ h => eventual_lower nu hu hc hx h,fun t h => ?_⟩
  let δ := (t-x)/2
  have he : 0 < δ := by unfold δ; linarith
  have hh : ∀ᶠ n in atTop, y-x-δ < v n-u n :=
    eventual_lower (a := fun n i => b n i-a n i) (fun n i => sub_nonneg.mpr (hl n i))
      (fun n => (hv n).sub (hu n)) (fun i => (hd i).sub (hc i)) (hy.sub hx)
      (sub_lt_self _ he)
  filter_upwards [hh,ht.eventually_lt_const (show y < y+δ by linarith)] with n hn hm
  unfold δ at hn hm
  linarith only [hn,hm]

omit [MeasurableSpace Ω] in
theorem finite_series (P : Law Ω) {f : ι → Ω → ℝ} {g : Ω → ℝ}
    (h : ∀ p, HasSum (fun i => f i p) (g p)) :
    HasSum (fun i => P.E (f i)) (P.E g) := by
  obtain ⟨κ,i,Q,v,hq⟩ := P.finite
  simp only [hq,OAI.DilutedSpinGlass.FiniteLaw.expect]
  exact hasSum_sum (fun j (_ : j ∈ (univ : Finset κ)) => (h (v j)).mul_left (Q.weight j))

theorem geometric {q : ℝ} (h : q ∈ Set.Ico (0:ℝ) 1) (r : ℝ) :
    HasSum (fun j : ℕ => q^j * ((1-q)*r)) r := by
  have hh := (hasSum_geometric_of_lt_one h.1 h.2).mul_right ((1-q)*r)
  rwa [inv_mul_cancel_left₀ (sub_pos.mpr h.2).ne'] at hh

theorem near {a b c : ℕ → ℝ} (hb : Tendsto b atTop (𝓝 x))
    (hc : Survey.Vanishes c) (h : ∀ n, |a n-b n| ≤ c n) :
    Tendsto a atTop (𝓝 x) := by
  have hs : Tendsto (fun n => a n - b n) atTop (𝓝 0) := by
    exact squeeze_zero_norm (fun n => (Real.norm_eq_abs _).le.trans (h n)) hc
  simpa only [sub_add_cancel,zero_add] using hs.add hb

theorem pow_lip {x y : ℝ} (hx : Valid x) (hy : Valid y) (m : ℕ) :
    |x^m-y^m| ≤ m*|x-y| := by
  induction m with
  | zero => simp
  | succ m ih =>
    rw [pow_succ,pow_succ,Nat.cast_succ,add_mul,one_mul]
    refine (abs_sub_le _ (y^m*x) _).trans (add_le_add ?_ ?_)
    · rw [← sub_mul,abs_mul,abs_of_nonneg hx.1]
      exact (mul_le_of_le_one_right (abs_nonneg _) hx.2).trans ih
    rw [← mul_sub,abs_mul,abs_of_nonneg (pow_nonneg hy.1 _)]
    exact mul_le_of_le_one_left (abs_nonneg _) (pow_le_one₀ hy.1 hy.2)

end ThreeSat.Limits
