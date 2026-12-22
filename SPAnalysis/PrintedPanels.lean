module
public import CertifiedDecision
public import SPAnalysis.TrialLaws
import all SPAnalysis.TrialLaws
public meta import SPAnalysis.TrialLaws
public import SPAnalysis.CompactCarriers
import all SPAnalysis.CompactCarriers
public meta import SPAnalysis.CompactCarriers
public import PanelChecks
import all PanelChecks
public meta import PanelChecks
@[expose] public section


noncomputable section
open MeasureTheory

namespace SurveyPropagation.TrialLaw

/-- Rational faces read from the numerical project's own panel tables.
Array indices in the input are zero based. -/
private def panelData (k i : ℕ) : Option (ℕ × Array (ℕ × ℕ × ℕ)) := do
  let data ← (PanelChecks.loadPanels k).toOption
  let box ← data.panels[i]?
  guard (data.denominator = 10^9 && data.orders.size = 64 &&
         box.k = k && box.lower.size = 64 && box.upper.size = 64)
  let rows := (Array.range 64).map fun j => (data.orders[j]!,box.lower[j]!,box.upper[j]!)
  return (data.denominator,rows)

private def lower (f : ℕ × ℕ × ℕ) (d : ℕ) : ℚ := f.2.1/d
private def upper (f : ℕ × ℕ × ℕ) (d : ℕ) : ℚ := f.2.2/d

private def facesPass (r : SPA.Trial) (d : ℕ) (fs : Array (ℕ × ℕ × ℕ)) : Bool :=
  fs.all fun f => decide (lower f d < rationalMoment r f.1 ∧ rationalMoment r f.1 < upper f d)

private def panelPass (r : SPA.Trial) (i : ℕ) (M : ℚ) : Bool :=
  match panelData r.k i with
  | none => false
  | some (d,fs) => facesPass r d fs && decide (rationalInverse r < M)

/-- These two finite rational tests use the 64 orders in the printed
three- and four-SAT trials' actual panels. -/
private theorem three_faces : panelPass SPA.row3 33 (14/3) = true := by record_decision
private theorem four_faces : panelPass SPA.row4 6 5 = true := by record_decision

def inSmallPanel (k i : ℕ) (M : ℝ) (x : Law) : Prop :=
  match panelData k i with
  | none => False
  | some (d,fs) =>
    (∀ f ∈ fs, (lower f d : ℝ) < moment x f.1 ∧ moment x f.1 < (upper f d : ℝ)) ∧
      finiteInverse x ∧ inverseMoment x < M

private theorem mem_of_pass (r : SPA.Trial) (hr : Valid r) (i : ℕ) (M : ℚ)
    (test : panelPass r i M = true) : inSmallPanel r.k i M (law r hr) := by
  unfold panelPass at test
  unfold inSmallPanel
  cases e : panelData r.k i with
  | none => simp [e] at test
  | some v =>
    obtain ⟨d,fs⟩ := v
    simp only [e, Bool.and_eq_true,decide_eq_true_eq] at test
    refine ⟨?_, finite r hr, ?_⟩
    · intro f hf
      have he := Array.all_eq_true'.mp test.1 f hf
      simp only [decide_eq_true_eq] at he
      rw [moment_eq]
      exact ⟨by exact_mod_cast he.1, by exact_mod_cast he.2⟩
    · rw [inverse_eq]
      exact_mod_cast test.2

theorem printed_three_mem :
    inSmallPanel 3 33 (14/3) (law SPA.row3 (valid_printed _ (by simp [SPA.trials]))) := by
  convert mem_of_pass SPA.row3 (valid_printed _ (by simp [SPA.trials])) 33 (14/3) three_faces using 1; norm_num

theorem printed_four_mem :
    inSmallPanel 4 6 5 (law SPA.row4 (valid_printed _ (by simp [SPA.trials]))) := by
  exact mem_of_pass SPA.row4 (valid_printed _ (by simp [SPA.trials])) 6 5 four_faces

/-- The actual panel uses closed faces. Strict inequalities above certify
that the printed trial lies in its interior. -/
def smallCarrier (k i : ℕ) (M : ℝ) : Set Law :=
  match panelData k i with
  | none => ∅
  | some (d,fs) =>
    {x | (∀ f ∈ fs, (lower f d : ℝ) ≤ moment x f.1 ∧ moment x f.1 ≤ (upper f d : ℝ)) ∧
      finiteInverse x ∧ inverseMoment x ≤ M}

abbrev Face := ℕ × ℕ × ℕ
def panelFaces := panelData
def faceLow := lower
def faceHigh := upper

theorem carrier_faces {k i d : ℕ} {M : ℝ} {x : Law} {fs : Array Face}
    (hp : panelFaces k i=some (d,fs)) (hx : x∈smallCarrier k i M) {f : Face} (hf : f∈fs) :
    (faceLow f d : ℝ) ≤ moment x f.1 ∧ moment x f.1 ≤ (faceHigh f d : ℝ) := by
  change panelData k i=some (d,fs) at hp
  rw [smallCarrier,hp] at hx
  exact hx.1 f hf

theorem smallCarrier_cap {k i : ℕ} {M : ℝ} {x : Law} (hx : x ∈ smallCarrier k i M) :
    finiteInverse x ∧ inverseMoment x ≤ M := by
  unfold smallCarrier at hx
  split at hx
  · exact False.elim hx
  · exact hx.2

theorem closed_smallCarrier (k i : ℕ) (M : ℝ) : IsClosed (smallCarrier k i M) := by
  unfold smallCarrier
  split
  · exact isClosed_empty
  · rename_i d fs _
    have faces : IsClosed (⋂ f : ℕ × ℕ × ℕ, ⋂ (_ : f ∈ fs),
        {x : Law | (lower f d : ℝ) ≤ moment x f.1 ∧ moment x f.1 ≤ (upper f d : ℝ)}) :=
      isClosed_iInter fun f => isClosed_iInter fun _ =>
        (isClosed_le continuous_const (moment_continuous f.1)).inter
          (isClosed_le (moment_continuous f.1) continuous_const)
    have e : {x : Law | (∀ f ∈ fs, (lower f d : ℝ) ≤ moment x f.1 ∧ moment x f.1 ≤ (upper f d : ℝ)) ∧
        finiteInverse x ∧ inverseMoment x ≤ M} =
        (⋂ f : ℕ × ℕ × ℕ, ⋂ (_ : f ∈ fs), {x : Law | (lower f d : ℝ) ≤ moment x f.1 ∧ moment x f.1 ≤ (upper f d : ℝ)}) ∩
        {x | finiteInverse x ∧ inverseMoment x ≤ M} := by ext x; simp
    rw [e]
    exact faces.inter (inverse_cap_closed M)

theorem compact_smallCarrier (k i : ℕ) (M : ℝ) : IsCompact (smallCarrier k i M) :=
  closed_carrier_compact _ (closed_smallCarrier k i M) M (fun _ hx => smallCarrier_cap hx)

theorem inSmallPanel.mem_carrier {k i : ℕ} {M : ℝ} {x : Law} (hx : inSmallPanel k i M x) :
    x ∈ smallCarrier k i M := by
  unfold inSmallPanel at hx
  unfold smallCarrier
  cases e : panelData k i with
  | none => simp [e] at hx
  | some pair =>
    rcases pair with ⟨d,fs⟩
    rw [e] at hx
    exact ⟨fun f hf => ⟨(hx.1 f hf).1.le,(hx.1 f hf).2.le⟩,hx.2.1,hx.2.2.le⟩

end SurveyPropagation.TrialLaw
