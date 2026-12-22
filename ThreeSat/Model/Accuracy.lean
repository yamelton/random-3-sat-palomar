module
public import ThreeSat.Model.Insertion
import all ThreeSat.Model.Insertion
@[expose] public section


/-! Uniform error bounds for the conditional insertion laws. -/
open Filter Finset ThreeSat.Discrete Real ThreeSat.Matching ThreeSat.Scale
open scoped Classical Topology
noncomputable section

namespace ThreeSat.Model

open ThreeSat.Cavity

theorem choose_error {P : ℕ → ℝ → Prop}
    (h : ∀ δ : ℝ, 0 < δ → ∀ᶠ n in atTop, P n δ) :
    ∃ r : ℕ → ℝ, Tendsto r atTop (𝓝 0) ∧ ∀ᶠ n in atTop, P n (r n) := by
  let S (n : ℕ) := {e : ℝ | 0 ≤ e ∧ P n e}
  have hb (n : ℕ) : BddBelow (S n) := ⟨0,fun _ he => he.1⟩
  let a (n : ℕ) := 1 / ((n:ℝ)+1)
  have ha (n : ℕ) : 0 < a n := by unfold a; positivity
  have hh (n : ℕ) : ∃ r : ℝ, (S n).Nonempty →
      (r ∈ S n ∧ r < sInf (S n) + a n) := by
    by_cases hn : (S n).Nonempty
    · obtain ⟨r,hr⟩ := exists_lt_of_csInf_lt hn (lt_add_of_pos_right _ (ha n))
      exact ⟨r,fun _ => hr⟩
    exact ⟨0,fun h => (hn h).elim⟩
  choose r hr using hh
  refine ⟨r, Metric.tendsto_nhds.mpr ?_,?_⟩
  · intro δ hd
    have H : Tendsto a atTop (𝓝 0) :=
      (tendsto_atTop_mono (fun n => le_add_of_nonneg_right zero_le_one) clock_top).const_div_atTop 1
    filter_upwards [h _ (half_pos hd),H.eventually (gt_mem_nhds (half_pos hd))] with i hi hi'
    have hm : δ/2 ∈ S i := ⟨(half_pos hd).le,hi⟩
    obtain ⟨hm',ht⟩ := hr i ⟨_,hm⟩
    rw [Real.dist_eq,sub_zero,abs_of_nonneg hm'.1]
    linarith only [ht,hi',csInf_le (hb i) hm]
  · filter_upwards [h 1 zero_lt_one] with i hi
    exact (hr i ⟨1,zero_le_one,hi⟩).1.2

theorem clip_limit {f g : ℕ → ℝ} (hg : Tendsto g atTop (𝓝 0))
    (h : ∀ τ, 0 < τ → τ ≤ 1 → ∃ C : ℝ, ∀ᶠ n in atTop, |f n| ≤ τ + C*g n) :
    Tendsto f atTop (𝓝 0) := by
  refine Metric.tendsto_nhds.mpr ?_
  intro ε he
  let τ := min (ε/2) 1
  obtain ⟨C,hC⟩ := h τ (lt_min (half_pos he) zero_lt_one) (min_le_right _ _)
  have H := hg.const_mul C
  rw [mul_zero] at H
  filter_upwards [hC,H.eventually (gt_mem_nhds (half_pos he))] with n hn ht
  rw [Real.dist_eq,sub_zero]
  linarith only [hn,ht,show τ ≤ ε/2 from min_le_left _ _]

namespace Template.Insertion

variable {T : Template} {J Y I : Type} [Fintype J] [Fintype Y] (D : T.Insertion J Y I)
    {W : Window T.C} {ε : ℝ} {b : ℕ} {δ : ℝ}

structure Good (W : Window T.C) (b : ℕ) (δ : ℝ) : Prop where
  partners : ∀ g, 0 < (T.seen W b).atom g →
    Partners (D.product W b g) (D.uniform g) D.kernelAt (D.lab g) D.check D.bound δ
  distinct : ∀ g, 0 < (T.seen W b).atom g → D.mismatch g ≤ δ

variable {D}

theorem AccurateLimit.good (h : D.AccurateLimit) (hw : T.Runs W ε) (hδ : 0 < δ) :
    ∀ᶠ b in atTop, D.Good W b δ := by
  have he : ∀ᶠ z in W.region, D.Accurate z.2 δ := by
    simpa only [move,tsub_zero] using h hw 0 δ hδ
  filter_upwards [hw.ordinary,sample_region (T := T) (W := W)
    (Q := fun _ x => D.Accurate x δ) he] with b ho hc
  constructor
  · intro g hg
    refine ⟨?_,D.toRequest.check_range,?_⟩
    · rintro ⟨y,z⟩ hz
      obtain ⟨hz',rfl⟩ := posterior_cases hg ((Law.prod_pos _ _ (y,z)).mp hz).2
      exact (hc z hz').cap z rfl (ho z hz').2.2 y
    · rintro ⟨y,z⟩ hz i hi
      obtain ⟨hz',rfl⟩ := posterior_cases hg ((Law.prod_pos _ _ (y,z)).mp hz).2
      exact (hc z hz').density z rfl (ho z hz').2.2 y i hi
  · intro g hg
    obtain ⟨z,hz,rfl⟩ := seen_cases hg
    exact (hc z hz).distinct z rfl (ho z hz).2.2

theorem AccurateLimit.rate (h : D.AccurateLimit) (hw : T.Runs W ε) :
    ∃ r : ℕ → ℝ, Tendsto r atTop (𝓝 0) ∧ ∀ᶠ b in atTop, D.Good W b (r b) :=
  choose_error fun _ => h.good hw

theorem Good.cap (h : D.Good W b δ) :
    Capped (T.seen W b) (D.actual W b) D.uniform D.bound :=
  fun g hg => (h.partners g hg).cap

theorem Good.increment (h : D.Good W b δ) :
    D.increment W b ∈ Set.Icc (0:ℝ) (log D.bound) := h.cap.bound

end Template.Insertion
end ThreeSat.Model
