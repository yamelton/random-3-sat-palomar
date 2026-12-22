module
public import ThreeSat.Path.LogGap
import all ThreeSat.Path.LogGap
@[expose] public section


/-! Composition and integrability of two-message tests of at most inverse-gap growth. -/

open Real MeasureTheory Set ThreeSat.Stability ThreeSat.Tree
noncomputable section

namespace ThreeSat.Path

structure Growth (f : Test) (c : ℝ) : Prop where
  pos : 0 ≤ c
  meas : Measurable f
  nonneg : ∀ s, 0 ≤ f s
  le : ∀ s, f s ≤ c*envelope s

theorem env_pos (s : Couple) : 0 < envelope s := add_pos (ip s.1) (ip s.2)
@[fun_prop] theorem env_meas : Measurable envelope := by unfold envelope; fun_prop

variable {α : Type*} [MeasurableSpace α] {μ : Measure α}

theorem mean_le {f g : α → ℝ} {a : ℝ} (hf : Measurable f) (hn : ∀ x, 0 ≤ f x)
    (hg : Mean μ g a) (hu : ∀ x, f x ≤ g x) :
    Integrable f μ ∧ ∫ x, f x ∂μ ≤ a := by
  have hi := hg.integrable.mono' hf.aestronglyMeasurable (ae_of_all _ fun x => by
    rw [Real.norm_eq_abs,abs_of_nonneg (hn x)]; exact hu x)
  exact ⟨hi,(Mean.of_int hi).mono hg hu⟩

theorem Growth.apply {f : Test} {c : ℝ} (h : Growth f c)
    {t : α → Couple} (ht : Measurable t) {e : ℝ}
    (hm : Mean μ (fun x => envelope (t x)) e) :
    Integrable (fun x => f (t x)) μ ∧ (∫ x, f (t x) ∂μ) ≤ c*e :=
  mean_le (h.meas.comp ht) (fun _ => h.nonneg _) (hm.scale c) (fun _ => h.le _)

theorem Growth.average {f : Test} {c : ℝ} (h : Growth f c) {ν : Measure Couple} {e : ℝ}
    (hm : Mean ν envelope e) :
    Integrable f ν ∧ (∫ s, f s ∂ν) ≤ c*e :=
  mean_le h.meas h.nonneg (hm.scale c) h.le

theorem Growth.mono {f : Test} {a b : ℝ} (h : Growth f a) (hab : a ≤ b) : Growth f b :=
  ⟨h.pos.trans hab,h.meas,h.nonneg,fun s => (h.le s).trans
    (mul_le_mul_of_nonneg_right hab (env_pos s).le)⟩

theorem Growth.narrower {f : Test} {a : ℝ} (h : Growth f a)
    {g : Test} (hg : Measurable g) (hn : ∀ s, 0 ≤ g s) (hu : ∀ s, g s ≤ f s) :
    Growth g a :=
  ⟨h.pos,hg,hn,fun s => (hu s).trans (h.le s)⟩

theorem dist_growth : Growth distance 2 := by
  refine ⟨by norm_num,distance_meas,distance_nonneg,?_⟩
  intro s
  have hl := (log_odds s).trans (odds_upper s)
  have he : radial s ≤ envelope s :=
    (radial_upper s).trans ((il s.1).trans (le_add_of_nonneg_right (ip _).le))
  change logCost s ≤ envelope s at hl
  unfold distance
  linarith only [he,hl]

theorem path_bound (P : Process) {δ c : ℝ} {f : Test}
    (hδ : 0 < δ) (hw : weakAvg P δ ≤ 3/40) (hc : 0 ≤ c)
    (hf : Measurable f) (hn : ∀ s, 0 ≤ f s) (hu : ∀ s, f s ≤ c*control P δ s) (n : ℕ) :
    Growth ((op P)^[n] f) (c*(factor P δ + 2)*speed P^n) := by
  obtain ⟨hm,h₀,h₁⟩ := iterate_test P hδ hw hc hf hn hu n
  have hs := factor_pos P hδ
  have hp := speed_pos P
  refine ⟨by positivity,hm,h₀,?_⟩
  intro s
  exact (h₁ s).trans ((mul_le_mul_of_nonneg_left (control_upper P hδ s)
    (show 0 ≤ c*speed P^n by positivity)).trans_eq (by ring))

theorem env_coupling (P : Process) {ν : Measure Couple}
    (hl : ν.map Prod.fst = P.data.ν) (hr : ν.map Prod.snd = P.data.ν) :
    Mean ν envelope (gapAvg P + gapAvg P) :=
  (mean_pull measurable_fst hl (gap_mean P)).add (mean_pull measurable_snd hr (gap_mean P))

theorem env_iid (P : Process) : Mean (P.data.ν.prod P.data.ν) envelope (gapAvg P + gapAvg P) :=
  ((gap_mean P).fst P.data.ν).add ((gap_mean P).snd P.data.ν)

end ThreeSat.Path
