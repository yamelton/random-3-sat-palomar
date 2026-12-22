module
public import CertifiedDecision
public import SPAnalysis.OrbitReceipt
import all SPAnalysis.OrbitReceipt
public meta import SPAnalysis.OrbitReceipt
public import SPAnalysis.OrbitInputCoordinates
import all SPAnalysis.OrbitInputCoordinates
public meta import SPAnalysis.OrbitInputCoordinates
public import SPAnalysis.SmallOrbitReduction
import all SPAnalysis.SmallOrbitReduction
public meta import SPAnalysis.SmallOrbitReduction
@[expose] public section


noncomputable section
open Set MeasureTheory SurveyPropagation SurveyPropagation.TrialLaw
namespace SPA.Global
set_option maxRecDepth 8000
open ThreeBox

theorem output_in_panel {k i : ℕ} {d : Domain} (w : DomainFacts k i d) {x : SurveyPropagation.Law}
    {out : Box} (len : out.size=64) (mx : MomentBox out x) (fin : finiteInverse x)
    (cap : inverseMoment x≤(groupCap k:ℝ)) (test : 0<(membershipSlack out d.inner).lo) : x∈smallClass k i := by
  change x∈smallCarrier k i (groupCap k:ℝ)
  unfold smallCarrier
  have ed := w.loaded
  unfold panelFaces at ed
  rw [ed]
  refine ⟨?_,fin,cap⟩
  intro f hf
  obtain ⟨j,hj,eqn⟩ := Array.mem_iff_getElem.mp hf
  have r : j < 64 := w.num_faces ▸ hj
  have eqf : w.faces[j]! = f := by simpa [getElem!_pos w.faces j hj] using eqn
  have fit := w.fit j r
  change _ ∧ _ ∧ _ ∧ _ ∧ _ ∧ _ at fit
  rw [eqf] at fit
  obtain ⟨ord,_,_,low,hi,zero⟩ := fit
  have slack := slack_coords (inner:=d.inner) (outer:=out) j (len ▸ r)
  have hiI : out[j]!.hi≤d.inner[j]!.hi := by linarith only [test,slack.1]
  have loI (pos : 0<d.inner[j]!.lo) : d.inner[j]!.lo≤out[j]!.lo := by linarith only [test,slack.2 pos]
  have m := mx j r
  rw [←ord] at m
  change (faceLow f w.den:ℝ)≤SurveyPropagation.moment x f.1 ∧ SurveyPropagation.moment x f.1≤(faceHigh f w.den:ℝ)
  constructor
  · by_cases p : 0<d.inner[j]!.lo
    · have e := (div_le_div_iff_of_pos_right I.unit_pos).2 (by exact_mod_cast loI p : ((d.inner[j]!).lo:ℝ)≤out[j]!.lo)
      exact (Rat.cast_le.mpr low).trans ((cast_qLo _).symm ▸ (e.trans m.1))
    · rw [zero (le_of_not_gt p),Rat.cast_zero]; exact moment_nonneg _ _
  · have e := (div_le_div_iff_of_pos_right I.unit_pos).2 (by exact_mod_cast hiI : ((out[j]!).hi:ℝ)≤d.inner[j]!.hi)
    exact (m.2.trans e).trans (by simpa only [cast_qHi] using! (Rat.cast_le (K:=ℝ)).mpr hi)

/-- A one-step assertion on the 64 real moments. The inverse bound, which
is needed at intermediate iterates, is already verified separately. -/
def RealOrbitImage : Prop :=
  ∀ k (hk : k=3 ∨ k=4) (i : Fin (panelCount k)) (d : Domain), DomainFacts k i d →
  ∀ M, orbitMatrices=some M → ∀ t∈panelRegion k i, ∀ b out iv,
    orbitImage M d b=some (out,iv) → ∀ x : SurveyPropagation.Law,
    MomentBox b x → finiteInverse x → inverseMoment x≤(groupCap k:ℝ) →
    out.size=64 ∧ MomentBox out (update k (by omega) t.toNNReal x)

private theorem successful_input {M : OrbitMatrices} {d : Domain} {b out : Box} {iv : I}
    (h : orbitImage M d b=some (out,iv)) : ∃ v,inputBox b d=some v := by
  change (inputBox b d >>= _)=some (out,iv) at h
  cases e : inputBox b d with
  | none => rw [e] at h; contradiction
  | some v => exact ⟨v,rfl⟩

theorem small_orbits_of_image (images : RealOrbitImage) (k : ℕ) (hk : k=3 ∨ k=4) :
    SmallOrbitProperties k hk := by
  intro i t ht
  obtain ⟨ds,M,ed,built,row⟩ := small_orbit_rows hk
  let d := ds[i.val]!
  obtain ⟨D⟩ := domain_facts hk i ed
  obtain ⟨r,pass⟩ := row i
  let lawN := ordinary k (by omega) t.toNNReal
  let P (n : ℕ) (b : Box) := b.size=64 ∧ MomentBox b (lawN n) ∧ finiteInverse (lawN n) ∧ inverseMoment (lawN n)≤(groupCap k:ℝ)
  have base : P 0 startBox := by
    have size : startBox.size=64 := by record_decision
    have fin := (SurveyPropagation.Common.initial_mem k).2.2.1
    have K : inverseMoment initial=2 := by
      change (∫ r : Message, (1-(r:ℝ))⁻¹ ∂Measure.dirac half) = 2
      norm_num [half]
    have cap : (2:ℝ)≤(groupCap k:ℝ) := by rcases hk with rfl|rfl <;> norm_num [groupCap]
    exact ⟨size,start_contains,fin,K ▸ cap⟩
  have next (x : SurveyPropagation.Law) (b o : Box) (iv : I) (mx : MomentBox b x) (f : finiteInverse x)
      (cap : inverseMoment x≤(groupCap k:ℝ)) (success : orbitImage M d b=some (o,iv)) :
      o.size=64 ∧ MomentBox o (update k (by omega) t.toNNReal x) ∧ finiteInverse (update k (by omega) t.toNNReal x) ∧
        inverseMoment (update k (by omega) t.toNNReal x)≤(groupCap k:ℝ) := by
    obtain ⟨v,en⟩ := successful_input success
    obtain ⟨tr⟩ := inputTrace en
    have io := images k hk i d D M built t ht b o iv success x mx f cap
    exact ⟨io.1,io.2,(input_mass hk i ht D tr mx f cap).2.2⟩
  have advance (n : ℕ) (b o : Box) (iv : I) (prev : P n b) (success : orbitImage M d b=some (o,iv)) : P (n+1) o := by
    have res := next (lawN n) b o iv prev.2.1 prev.2.2.1 prev.2.2.2 success
    simpa only [P,lawN,ordinary,Function.iterate_succ_apply'] using res
  obtain ⟨full,iv,last,calcFull,slack,past,entered⟩ := orbit_trace pass P base advance
  refine ⟨⟨d.entry,output_in_panel D past.1 past.2.1 past.2.2.1 past.2.2.2 entered⟩,?_⟩
  intro x hx
  have cap := smallCarrier_cap hx
  have res := next x d.box full iv (full_box_input D hx) cap.1 cap.2 calcFull
  exact output_in_panel D res.1 res.2.1 res.2.2.1 res.2.2.2 slack

theorem all_k_of_real_orbit_image (images : RealOrbitImage) : WeakConvergenceAndUniqueZero :=
  all_k_of_small_orbits (small_orbits_of_image images)

end SPA.Global
