module
public import CertifiedDecision
public import SurveyLink.Zero
import all SurveyLink.Zero
public meta import SurveyLink.Zero
@[expose] public section


/-!
The actual law at the selected zero, with its fixed point equation,
normalization, inverse moment bound, and first two moment enclosures.
The source of the faces is panel 33 (zero based) in the published Lean data.
-/

open SurveyPropagation SurveyPropagation.TrialLaw MeasureTheory Set Filter
open scoped NNReal Topology

noncomputable section

namespace ThreeSat.Link

def family : ℝ → Law := selected.2.choose

theorem selection : isSelection 3 (by decide) family := selected.2.choose_spec.1

def survey : Law := family rSP

def rate := countRate 3 rSP.toNNReal

theorem rate_eq : (rate : ℝ) = 3*rSP/2 := by
  simp [rate, countRate, Real.coe_toNNReal _ positive.le]

theorem rate_bounds : (63:ℝ)/10 < rate ∧ (rate:ℝ) < 641/100 := by
  obtain ⟨hl, hu⟩ := bracket_rSP
  norm_num [lowerEndpoint, threeSharperDensity] at hl hu
  rw [rate_eq]
  constructor <;> linarith

theorem fixed : update 3 (by decide) rSP.toNNReal survey = survey :=
  (selection rSP selected.1).2.1

theorem score_zero : score 3 (by decide) rSP.toNNReal survey = 0 :=
  selected.2.choose_spec.2

theorem balance : rootCost rSP.toNNReal survey = 2*rSP*clauseCost survey := by
  have h := score_zero
  rw [score_eq, Real.coe_toNNReal _ positive.le] at h
  exact sub_eq_zero.mp h

def carrier := smallCarrier 3 33 (14/3)

theorem panel_mem {s : ℝ} (hl : (21:ℝ)/5 + 33/500 ≤ s)
    (hu : s ≤ 21/5 + 34/500) :
    family s ∈ carrier ∧ MapsTo (update 3 (by decide) s.toNNReal) carrier carrier := by
  let i := endpointPanel 3 (Or.inl rfl)
  have ht : s ∈ domain 3 := by
    norm_num [domain, leftDensity, rightDensity]
    constructor <;> linarith
  have panel : s ∈ panelRegion 3 i := by
    change _ ∧ s ∈ Icc (21/5+33*(1/500)) (21/5+(33+1)*(1/500))
    exact ⟨ht, by constructor <;> linarith⟩
  obtain ⟨⟨N, entry⟩, inv⟩ := small_orbits 3 (Or.inl rfl) i _ panel
  let p := smallPanel (Or.inl rfl) i panel N entry inv
  have eq : p.carrier = carrier := by
    change smallClass 3 i = _
    norm_num [smallClass, i, endpointPanel, SPA.Global.groupCap, carrier]
  obtain ⟨y, hy, _, lim, _⟩ := selected_from_moment_contraction 3 (by decide)
    s.toNNReal p.carrier p.compact p.N p.entry p.invariant
    p.q_nonneg p.q_lt_one p.w p.w_pos p.summable p.contraction
  have eqn := tendsto_nhds_unique lim (selection s ht).1
  rw [← eq, ← eqn]
  exact ⟨hy,p.invariant⟩

theorem survey_mem : survey ∈ carrier := by
  obtain ⟨hl, hu⟩ := bracket_rSP
  norm_num [lowerEndpoint, threeSharperDensity] at hl hu
  exact (panel_mem (s := rSP) (by linarith) (by linarith)).1

theorem cap : finiteInverse survey ∧ inverseMoment survey ≤ 14/3 :=
  smallCarrier_cap survey_mem

private def facesPresent : Bool :=
  match panelFaces 3 33 with
  | none => false
  | some (d, fs) => decide (d = 10^9 ∧ (1, 429054628, 429395728) ∈ fs ∧
                           (2, 266963950, 267660523) ∈ fs)

private theorem faces_ok : facesPresent = true := by record_decision

theorem first_two {x : Law} (hx : x ∈ carrier) :
    moment x 1 ∈ Icc (429054628/10^9) (429395728/10^9) ∧
    moment x 2 ∈ Icc (266963950/10^9) (267660523/10^9) := by
  have ok := faces_ok
  unfold facesPresent at ok
  cases h : panelFaces 3 33 with
  | none => simp [h] at ok
  | some p =>
    obtain ⟨d, fs⟩ := p
    simp only [h, decide_eq_true_eq] at ok
    obtain ⟨rfl, f1, f2⟩ := ok
    have a := carrier_faces h hx f1
    have b := carrier_faces h hx f2
    have lo (f : Face) (n : ℕ) : faceLow f n = (f.2.1:ℚ)/n := rfl
    have hi (f : Face) (n : ℕ) : faceHigh f n = (f.2.2:ℚ)/n := rfl
    simpa [mem_Icc, lo, hi, show (10:ℝ)^9 = 1000000000 by norm_num] using And.intro a b

theorem mean_bounds : 428/1000 < moment survey 1 ∧ moment survey 1 < 430/1000 := by
  obtain ⟨hl,hu⟩ := (first_two survey_mem).1
  constructor <;> linarith

end ThreeSat.Link
