module
public import SPAnalysis.SmallInput
import all SPAnalysis.SmallInput
public import SPAnalysis.SmallGramTests
import all SPAnalysis.SmallGramTests
public import SPAnalysis.CheckedSections
import all SPAnalysis.CheckedSections
public import SPAnalysis.RateSections
import all SPAnalysis.RateSections
@[expose] public section


noncomputable section
open Set SurveyPropagation SurveyPropagation.Fourier SurveyPropagation.TrialLaw
open scoped NNReal
namespace SPA.Global
open ThreeBox

def panelBounds (k i : ℕ) := (groupBox k i).getD default
def panelUpper (k i : ℕ) := inputUpper (panelBounds k i) (groupCap k:ℝ)
def panelFactor (k : ℕ) : ℝ := if k=3 then 98/100 else 99/100
def panelScale (k i : ℕ) : ℝ := (groupStop k i:ℝ)*k*((k-1:ℕ):ℝ)/2

theorem groupBox_present {k : ℕ} (hk : k=3 ∨ k=4) (i : Fin (panelCount k)) :
    groupBox k i=some (panelBounds k i) := by
  have p := small_data_ok hk i
  cases h : groupBox k i.val with
  | none => simp [panelInputTest,h] at p
  | some b => simp [panelBounds,h]

theorem panel_upper_positive {k : ℕ} (hk : k=3 ∨ k=4) (i : Fin (panelCount k)) (j : ℕ) :
    0<panelUpper k i j := by
  have hp := panel_input_facts hk i (groupBox_present hk i)
  obtain ⟨d,fs,_,heads⟩ := hp.1
  by_cases hj : j<headSize
  · have h := heads j hj
    cases e : faceEnvelope d fs j with
    | none => simp [headTest,e] at h
    | some f =>
      obtain ⟨v,w⟩ := f
      simp only [headTest,e,decide_eq_true_eq] at h
      rw [panelUpper,inputUpper,if_pos hj,←cast_qHi]; exact_mod_cast h.2.2.2.1
  · rw [panelUpper,inputUpper,if_neg hj]
    apply div_pos _ (by positivity)
    rcases hk with rfl|rfl <;> norm_num [groupCap]

theorem small_density_range {k : ℕ} (hk : k=3 ∨ k=4) (i : Fin (panelCount k)) {t : ℝ} (ht : t∈panelRegion k i) :
    (0:ℝ)<(groupStart k i:ℝ) ∧ (groupStart k i:ℝ)≤t ∧ t≤(groupStop k i:ℝ) := by
  refine ⟨(panel_input_facts hk i (groupBox_present hk i)).2.2.2.2.2,?_⟩
  rcases hk with rfl|rfl
  · change _ ∧ 21/5+(i.val:ℝ)*(1/500)≤t ∧ t≤21/5+((i.val:ℝ)+1)*(1/500) at ht
    have l : i.val/10*10 ≤ i.val := by omega
    have u : i.val+1 ≤ i.val/10*10+10 := by omega
    have lr : ((i.val/10:ℕ):ℝ)*10≤(i.val:ℝ) := by exact_mod_cast l
    have ur : (i.val:ℝ)+1≤((i.val/10:ℕ):ℝ)*10+10 := by exact_mod_cast u
    constructor <;> push_cast [groupStart,groupStop,cellStart,smallStride] <;> norm_num <;>
      linarith only [ht.2.1,ht.2.2,lr,ur]
  · change _ ∧ 909/100+(i.val:ℝ)*(2001/16000)≤t ∧ t≤909/100+((i.val:ℝ)+1)*(2001/16000) at ht
    norm_num [groupStart,groupStop,cellStart,smallStride] <;> constructor <;> linarith only [ht.2.1,ht.2.2]

theorem panel_scale_pos {k : ℕ} (hk : k=3 ∨ k=4) (i : Fin (panelCount k)) {t : ℝ} (ht : t∈panelRegion k i) :
    0<panelScale k i := by
  obtain ⟨a,b,c⟩ := small_density_range hk i ht
  have sp := (a.trans_le b).trans_le c
  have kp : 0<k := by omega
  have ep : 0<k-1 := by omega
  unfold panelScale; positivity

theorem panel_moment_bound {k : ℕ} (hk : k=3 ∨ k=4) (i : Fin (panelCount k)) {x : SurveyPropagation.Law}
    (hx : x∈smallCarrier k i (groupCap k:ℝ)) (j : ℕ) :
    SurveyPropagation.moment x (j+1)≤panelUpper k i j := by
  obtain ⟨inp⟩ := small_moment_input hk i (groupBox_present hk i) hx
  exact capped_input_upper inp (smallCarrier_cap hx).2 j

theorem small_rate_frame {k : ℕ} (hk : k=3 ∨ k=4) (i : Fin (panelCount k)) {t : ℝ} (ht : t∈panelRegion k i)
    {x y : SurveyPropagation.Law} (hx : x∈smallCarrier k i (groupCap k:ℝ)) (hy : y∈smallCarrier k i (groupCap k:ℝ))
    (s : Icc (0:ℝ) 1) (J : Finset ℕ) (g : ModeSpace) :
    let w := mixedWarnings (productLaw (k-1) (by omega) x) (productLaw (k-1) (by omega) y) s
    (∑ j ∈ J,(panelScale k i*(panelUpper k i j)^(k-2))*
      (inner ℝ (attenuationMap (countRate k t.toNNReal) w (unitCoord j)) g)^2)≤panelFactor k*‖g‖^2 := by
  let n := if k=3 then 4 else 16
  have data : Nonempty (SmallGramTests k n) := by
    rcases hk with rfl|rfl
    · exact three_checked_tests
    · exact four_checked_tests
  obtain ⟨data⟩ := data
  have gi : i.val/gramStride k<n := by
    have h := i.isLt
    rcases hk with rfl|rfl <;> norm_num [panelCount,gramStride,n] at h ⊢ <;> omega
  obtain ⟨b,r,eb,⟨tr⟩⟩ := data.row _ gi
  have ep : groupBox k i=some b := by
    simp only [groupBox,data.panels,Option.bind_some]
    exact eb
  have eqb : panelBounds k i=b := by simp [panelBounds,ep]
  obtain ⟨ix⟩ := small_moment_input hk i ep hx
  obtain ⟨iy⟩ := small_moment_input hk i ep hy
  obtain ⟨_,_,cap,lo,hi,_⟩ := panel_input_facts hk i ep
  obtain ⟨lp,lt',tu⟩ := small_density_range hk i ht
  let ρ : ℝ≥0 := countRate k (groupStart k i:ℝ).toNNReal
  have rd : (ρ:ℝ)=(k:ℝ)*(groupStart k i:ℝ)/2 := by
    simp [ρ,countRate,Real.coe_toNNReal _ lp.le,mul_comm]
  have rb : ρ≤countRate k t.toNNReal := by
    change (ρ:ℝ)≤(countRate k t.toNNReal:ℝ)
    rw [rd]; simp only [countRate,NNReal.coe_div,NNReal.coe_mul,NNReal.coe_natCast,NNReal.coe_ofNat,
      Real.coe_toNNReal t (lp.le.trans lt')]
    nlinarith only [mul_le_mul_of_nonneg_left lt' (Nat.cast_nonneg (α:=ℝ) k)]
  have dr : (scale b.left k).Contains (2*(ρ:ℝ)) := by convert I.contains_scale lo k using 1; rw [rd]; ring
  have wa : (momentScale k b.right).Contains (panelScale k i) := by
    convert! I.contains_overNat (I.contains_scale hi (k*(k-1))) (by decide : 0<2) using 1
    simp [panelScale,Nat.cast_mul,mul_assoc]
  let τ : ℝ := if k=3 then 1/2 else 1/10
  have params : 0≤τ ∧ τ<panelFactor k ∧ (qBound k).Contains (panelFactor k) ∧ (smallTau k).Contains τ := by
    rcases hk with rfl|rfl
    · exact ⟨by norm_num [τ],by norm_num [τ,panelFactor],I.contains_rat 98 100 (by decide),
        by simpa [smallTau,τ] using I.contains_rat 1 2 (by decide)⟩
    · exact ⟨by norm_num [τ],by norm_num [τ,panelFactor],I.contains_rat 99 100 (by decide),
        by simpa [smallTau,τ] using I.contains_rat 1 10 (by decide)⟩
  have one : 1≤(groupCap k:ℝ) := by rcases hk with rfl|rfl <;> norm_num [groupCap]
  let w := mixedWarnings (productLaw (k-1) (by omega) x) (productLaw (k-1) (by omega) y) s
  have ap := (panel_scale_pos hk i ht).le
  apply fixed_weight_frame_antitone w rb _ (fun j => mul_nonneg ap (pow_nonneg (panel_upper_positive hk i j).le _))
    (params.1.trans params.2.1.le) _ J g
  intro ids z
  simpa only [panelUpper,eqb] using checked_sections tr data.built (small_test_dimension hk tr) (by omega)
    x y ix iy s ρ params.1 params.2.1 params.2.2.1 params.2.2.2 dr wa ap cap one ids z

end SPA.Global
