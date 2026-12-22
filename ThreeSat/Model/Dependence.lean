module
public import ThreeSat.Model.Accuracy
import all ThreeSat.Model.Accuracy
@[expose] public section

open Filter Finset ThreeSat.Discrete Real ThreeSat.Matching ThreeSat.Scale
open scoped Classical Topology
noncomputable section

namespace ThreeSat.Model

open ThreeSat.Cavity
namespace Template.Insertion

variable {T : Template} {J Y I : Type} [Fintype J] [Fintype Y] (D : T.Insertion J Y I)
    {W : Window T.C} {ε : ℝ} {b : ℕ} {δ : ℝ}

def gap (W : Window T.C) (b : ℕ) (g : T.Public) :=
  (D.uniform g).E fun i =>
    ((D.product W b g).map (D.lab g i)).tv (D.compare W b g i)

def predictError (W : Window T.C) (r : ℕ → ℝ) (b : ℕ) :=
  r b + 2 * D.bound * (T.seen W b).E (D.gap W b)

omit [Fintype Y] in
theorem gap_le (W : Window T.C) (b : ℕ) (g : T.Public) :
    D.gap W b g ≤
      (T.queries D.kind g).E (T.decorrelation W b g) + D.mismatch g := by
  let f := T.decorrelation W b g (J := J)
  have he : D.gap W b g ≤ ((D.uniform g).map (D.pick g)).E f := by
    rw [Law.E_map]
    apply Law.E_mono
    intro i
    let s := D.pick g i
    let P := T.posterior W b g
    have H := D.prior.tv_prod D.prior (P.map (T.marksAt s)) (Law.tensor (D.msgs W b g i))
    rw [Law.tv_self,zero_add] at H
    exact H
  exact he.trans (sub_le_iff_le_add'.mp (Law.test_le _ _ f
    (fun s => show T.decorrelation W b g s ∈ Set.Icc (0:ℝ) 1 from Law.tv_range _ _)))

omit [Fintype Y] in
theorem gap_nn (W : Window T.C) (b : ℕ) (g : T.Public) : 0 ≤ D.gap W b g :=
  Law.E_nonneg _ (fun _ => (Law.tv_range _ _).1)

variable {D} {r : ℕ → ℝ}

theorem Good.error (hw : T.Runs W ε) (hr : Tendsto r atTop (𝓝 0))
    (h : ∀ᶠ b in atTop, D.Good W b (r b)) :
    Tendsto (D.predictError W r) atTop (𝓝 0) := by
  have he : Tendsto (fun b => (T.seen W b).E (D.gap W b)) atTop (𝓝 0) := by
    have ht := (hw.independence D.kind).add hr
    rw [zero_add] at ht
    refine squeeze_zero_norm' ?_ ht
    filter_upwards [h] with b hb
    rw [Real.norm_eq_abs,abs_of_nonneg (Law.E_nonneg _ (D.gap_nn W b))]
    conv_rhs => rhs; rw [← (T.seen W b).E_const (r b)]
    rw [← Law.E_add]
    exact Law.E_mono_pos _ fun g hg => (D.gap_le W b g).trans
      (add_le_add_right (hb.distinct g hg) _)
  simpa only [mul_zero,add_zero] using! hr.add (he.const_mul (2*D.bound))

theorem Good.sample_error (h : D.Good W b δ) (g : T.Public)
    (hg : 0 < (T.seen W b).atom g)
    {C : ℝ} (hC : 0 ≤ C) (f : (J → T.Msg) → ℝ) (hf : ∀ q, |f q| ≤ C) :
    |(D.uniform g).E (fun i => f (D.msgs W b g i)) -
      (D.reference (T.empirical W b g)).E f| ≤ 2*C*δ := by
  rw [D.toRequest.reference_empirical]
  have H := ((D.uniform g).map (D.pick g)).bounded_diff (T.queries D.kind g) hC
    (fun s => f (fun j => T.message W b g (s j))) (fun _ => hf _)
  exact H.trans (mul_le_mul_of_nonneg_left (h.distinct _ hg) (by positivity))

theorem Good.score_error (h : D.Good W b δ) (g : T.Public)
    (hg : 0 < (T.seen W b).atom g) {τ : ℝ} (ht : 0 < τ) (hu : τ ≤ 1) :
    |(D.actual W b g).KL (D.uniform g) - D.score (T.empirical W b g)| ≤
      τ + modulus D.bound τ * (δ + 2*D.bound*D.gap W b g) + 2*D.ceiling*δ := by
  have H := (h.partners _ hg).product_score D.toRequest.one_le ht hu (D.compare W b g)
  have ha (i : I) : (D.compare W b g i).E D.check = D.Z (D.msgs W b g i) :=
    D.toRequest.independent _
  simp_rw [ha] at H
  exact (abs_sub_le _ _ _).trans (add_le_add H
    (h.sample_error g hg D.toRequest.ceiling_nn (fun q => phi (D.Z q))
      (fun q => Request.phi_le D.toRequest.one_le (D.toRequest.Z_range q))))

theorem AccurateLimit.score (h : D.AccurateLimit) (hw : T.Runs W ε) :
    Tendsto (fun b => D.increment W b - (T.seen W b).E
      (fun g => D.score (T.empirical W b g))) atTop (𝓝 0) := by
  obtain ⟨r,hr,hg⟩ := h.rate hw
  have he := Good.error hw hr hg
  refine Metric.tendsto_nhds.mpr ?_
  intro η hη
  let τ := min (η/2) 1
  have ht := show 0 < τ from lt_min (half_pos hη) zero_lt_one
  have hu := show τ ≤ 1 from min_le_right _ _
  have H := ((he.const_mul (modulus D.bound τ)).const_add τ).add
    (hr.const_mul (2*D.ceiling))
  rw [mul_zero,mul_zero,add_zero,add_zero] at H
  have hl : τ < η := (min_le_left _ _).trans_lt (half_lt_self hη)
  filter_upwards [hg,H.eventually (gt_mem_nhds hl)] with b hb h'
  rw [Real.dist_eq,sub_zero,increment,average,← Law.E_sub]
  apply lt_of_le_of_lt _ h'
  apply le_trans (Law.E_abs _ _)
  have he' := (T.seen W b).E_mono_pos fun g hy => hb.score_error g hy ht hu
  simp only [Law.E_add,Law.E_const,Law.E_scale] at he'
  exact he'

end Template.Insertion
end ThreeSat.Model
