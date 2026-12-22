module
public import SPAnalysis.SmallPanelData
import all SPAnalysis.SmallPanelData
public import SPAnalysis.Secant
import all SPAnalysis.Secant
public import SPAnalysis.ActiveWeights
import all SPAnalysis.ActiveWeights
public import SPAnalysis.DensityPanels
import all SPAnalysis.DensityPanels
@[expose] public section


noncomputable section
open Set SurveyPropagation SurveyPropagation.TrialLaw
namespace SPA.Global
open ThreeBox

theorem cast_qLo (v : I) : (qLo v:ℝ)=v.lower := by simp [qLo,I.lower]
theorem cast_qHi (v : I) : (qHi v:ℝ)=v.upper := by simp [qHi,I.upper]
theorem contains_of_q {v : I} {a : ℚ} (h : qEncloses v a) : v.Contains (a:ℝ) := by
  rw [I.Contains,←cast_qLo,←cast_qHi]
  exact ⟨by exact_mod_cast h.1,by exact_mod_cast h.2⟩

private theorem secant_faces {k i d h : ℕ} {fs : Array Face} {x : SurveyPropagation.Law} {M : ℝ}
    (hp : panelFaces k i=some (d,fs)) (hx : x∈smallCarrier k i M) {p l r : Face}
    (pm : p∈fs) (lm : l∈fs) (rm : r∈fs) (pl : p.1 < l.1) (lh : l.1 < h) (hr : h < r.1) :
    (secLow d h p l r:ℝ)≤SurveyPropagation.moment x h ∧
      SurveyPropagation.moment x h≤(secHigh d h l r:ℝ) := by
  have sec := moment_secant x pl lh.le hr.le (lh.trans hr)
  have pp := carrier_faces hp hx pm
  have ll := carrier_faces hp hx lm
  have rr := carrier_faces hp hx rm
  let a := (r.1:ℝ)-h
  let b := (h:ℝ)-l.1
  let w := (r.1:ℝ)-l.1
  let C := a*b/(2*((l.1:ℝ)-p.1)^2)
  have a0 : 0≤a := sub_nonneg.mpr (by exact_mod_cast hr.le)
  have b0 : 0≤b := sub_nonneg.mpr (by exact_mod_cast lh.le)
  have w0 : 0<w := sub_pos.mpr (by exact_mod_cast lh.trans hr)
  have c0 : 0≤C := div_nonneg (mul_nonneg a0 b0) (by positivity)
  have high := add_le_add (mul_le_mul_of_nonneg_left ll.2 a0) (mul_le_mul_of_nonneg_left rr.2 b0)
  have low := add_le_add (mul_le_mul_of_nonneg_left ll.1 a0) (mul_le_mul_of_nonneg_left rr.1 b0)
  have cp := mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left pp.2 c0) w0.le
  have err : w*b*a/(2*((l.1:ℝ)-p.1)^2)*SurveyPropagation.moment x p.1 =
      w*(C*SurveyPropagation.moment x p.1) := by dsimp only [C]; ring
  change 0≤a*SurveyPropagation.moment x l.1+b*SurveyPropagation.moment x r.1-w*SurveyPropagation.moment x h ∧
    a*SurveyPropagation.moment x l.1+b*SurveyPropagation.moment x r.1-w*SurveyPropagation.moment x h ≤ _ at sec
  rw [err] at sec
  simp only [secLow,secHigh,Rat.cast_sub,Rat.cast_div,Rat.cast_mul,Rat.cast_add,Rat.cast_pow,
    Rat.cast_natCast,Rat.cast_ofNat]
  change (_/w-C*(faceHigh p d:ℝ)≤_ ∧ _≤_/w)
  constructor
  · rw [sub_le_iff_le_add,div_le_iff₀ w0]
    linarith only [low,sec.2,cp]
  · rw [le_div_iff₀ w0]
    linarith only [high,sec.1]

private theorem member_of_lookup {α : Type} {v : Array α} {i : ℕ} {x : α}
    (h : v[i]?=some x) : x∈v := by
  by_cases hi : i<v.size
  · rw [getElem?_pos v i hi,Option.some.injEq] at h
    exact h ▸ Array.getElem_mem hi
  · simp [getElem?_neg v i hi] at h

theorem faceEnvelope_sound {k i d j : ℕ} {fs : Array Face} {x : SurveyPropagation.Law} {M : ℝ}
    (hp : panelFaces k i=some (d,fs)) (hx : x∈smallCarrier k i M) {v w : ℚ}
    (he : faceEnvelope d fs j=some (v,w)) : (v:ℝ)≤SurveyPropagation.moment x (j+1) ∧
      SurveyPropagation.moment x (j+1)≤(w:ℝ) := by
  let s := segments[j]!
  cases el : fs[s.l]? with
  | none => simp [faceEnvelope,←show s=segments[j]! from rfl,el] at he
  | some l =>
    have lm := member_of_lookup el
    by_cases atOrder : l.1=j+1
    · simp [faceEnvelope,←show s=segments[j]! from rfl,el,atOrder] at he
      obtain ⟨rfl,rfl⟩ := he
      simpa [←atOrder] using carrier_faces hp hx lm
    · cases er : fs[s.u]? with
      | none => simp [faceEnvelope,←show s=segments[j]! from rfl,el,atOrder,er] at he
      | some r =>
        cases ep : fs[s.prior]? with
        | none => simp [faceEnvelope,←show s=segments[j]! from rfl,el,atOrder,er,ep] at he
        | some p =>
          by_cases ok : (p.1<l.1 ∧ l.1≤j) ∧ j+1<r.1
          · simp [faceEnvelope,←show s=segments[j]! from rfl,el,atOrder,er,ep,ok] at he
            obtain ⟨rfl,rfl⟩ := he
            have h := secant_faces hp hx (member_of_lookup ep) lm (member_of_lookup er) ok.1.1 (Nat.lt_succ_of_le ok.1.2) ok.2
            exact ⟨by simpa using max_le (moment_nonneg x _) h.1,h.2⟩
          · simp [faceEnvelope,←show s=segments[j]! from rfl,el,atOrder,er,ep,ok] at he

theorem small_data_ok {k : ℕ} (hk : k=3 ∨ k=4) (i : Fin (panelCount k)) :
    panelInputTest k i=true := by
  rcases hk with rfl|rfl
  · exact List.all_eq_true.mp three_input_tests i.val (List.mem_range.mpr i.isLt)
  · exact List.all_eq_true.mp four_input_tests i.val (List.mem_range.mpr i.isLt)

theorem panel_input_facts {k : ℕ} (hk : k=3 ∨ k=4) (i : Fin (panelCount k)) {b : MomentBounds}
    (eb : groupBox k i=some b) :
    (∃ d fs, panelFaces k i=some (d,fs) ∧ ∀ j < headSize,headTest k d fs b j=true) ∧
    tailTest k b=true ∧ b.cap.Contains (groupCap k:ℝ) ∧ b.left.Contains (groupStart k i:ℝ) ∧
      b.right.Contains (groupStop k i:ℝ) ∧ (0:ℝ)<(groupStart k i:ℝ) := by
  have p := small_data_ok hk i
  cases ef : panelFaces k i.val with
  | none => simp [panelInputTest,eb,ef] at p
  | some f =>
    obtain ⟨d,fs⟩ := f
    simp only [panelInputTest,eb,ef,Bool.and_eq_true,decide_eq_true_eq] at p
    refine ⟨⟨d,fs,rfl,fun j hj => List.all_eq_true.mp p.1.1 j (List.mem_range.mpr hj)⟩,
      p.1.2,contains_of_q p.2.1,contains_of_q p.2.2.1,contains_of_q p.2.2.2.1,?_⟩
    exact_mod_cast p.2.2.2.2

private theorem head_sound {k i d j : ℕ} {fs : Array Face} {x : SurveyPropagation.Law}
    (hp : panelFaces k i=some (d,fs)) (hx : x∈smallCarrier k i (groupCap k:ℝ)) {b : MomentBounds}
    (he : headTest k d fs b j=true) :
    b.lower[j]!.Contains b.lower[j]!.lower ∧ b.upper[j]!.Contains b.upper[j]!.upper ∧
      0≤b.lower[j]!.lower ∧ b.lower[j]!.lower≤SurveyPropagation.moment x (j+1) ∧
      SurveyPropagation.moment x (j+1)≤b.upper[j]!.upper := by
  cases e : faceEnvelope d fs j with
  | none => simp [headTest,e] at he
  | some f =>
    obtain ⟨v,w⟩ := f
    simp only [headTest,e,decide_eq_true_eq] at he
    have env := faceEnvelope_sound hp hx e
    have inv := smallCarrier_cap hx
    have lo : qLo b.lower[j]! ≤ qHi b.lower[j]! := he.2.2.2.2.1
    have up : qLo b.upper[j]! ≤ qHi b.upper[j]! := he.2.2.2.2.2
    simp only [I.Contains,←cast_qLo,←cast_qHi]
    refine ⟨⟨le_rfl,by exact_mod_cast lo⟩,⟨by exact_mod_cast up,le_rfl⟩,
      by exact_mod_cast he.1,(show (qLo b.lower[j]!:ℝ)≤(v:ℝ) by exact_mod_cast he.2.1).trans env.1,?_⟩
    rcases j with _|j
    · exact env.2.trans (by exact_mod_cast he.2.2.1)
    · have ce := simple_inverse_moment x inv.1 (j+1) (by omega)
      have up' := ce.trans (div_le_div_of_nonneg_right (sub_le_sub_right inv.2 1) (by positivity))
      have cmp := he.2.2.1
      simp only [Nat.succ_ne_zero,if_false] at cmp
      have h : min (w:ℝ) (((groupCap k:ℝ)-1)/(2*(((j+1:ℕ):ℝ)+1)))≤(qHi b.upper[j+1]!:ℝ) := by
        exact_mod_cast cmp
      exact (le_min env.2 up').trans h

theorem small_moment_input {k : ℕ} (hk : k=3 ∨ k=4) (i : Fin (panelCount k)) {b : MomentBounds}
    (eb : groupBox k i=some b) {x : SurveyPropagation.Law} (hx : x∈smallCarrier k i (groupCap k:ℝ)) :
    Nonempty (MomentInput k b x) := by
  obtain ⟨⟨d,fs,ef,heads⟩,tail,_⟩ := panel_input_facts hk i eb
  have inv := smallCarrier_cap hx
  have head (j : ℕ) (hj : j<headSize) := head_sound ef hx (heads j hj)
  refine ⟨⟨fun j => b.lower[j]!.lower,fun j => b.upper[j]!.upper,inv.1,head,?_⟩⟩
  let H := headSize
  have hH : 0<H := by decide
  have last := (head (H-1) (by omega)).2.2.2.2
  rw [Nat.sub_add_cancel hH] at last
  have positive := moment_nonneg x H
  have pw := pow_le_pow_left₀ positive last (k-2)
  have sumLow := Finset.sum_le_sum (s:=Finset.range H) fun j hj => (head j (Finset.mem_range.mp hj)).2.2.2.1
  have split : (∑ j ∈ Finset.range (H+1),SurveyPropagation.moment x j) =
      1+∑ j ∈ Finset.range H,SurveyPropagation.moment x (j+1) := by
    rw [Finset.sum_range_succ',show SurveyPropagation.moment x 0=1 by simp [SurveyPropagation.moment],add_comm]
  have hm : (headMass b:ℝ)=∑ j ∈ Finset.range H,b.lower[j]!.lower := by simp [headMass,H,cast_qLo]
  have cmp := power_tail x inv.1 H (k-3)
  have exp1 : k-3+1=k-2 := by omega
  have exp2 : k-3+2=k-1 := by omega
  rw [exp1,exp2] at cmp
  have positiveR := sub_nonneg.mpr (moment_head_le_inverse x inv.1 (H+1))
  have ru : inverseMoment x-(∑ j ∈ Finset.range (H+1),SurveyPropagation.moment x j)≤
      (groupCap k:ℝ)-1-(headMass b:ℝ) := by rw [split,hm]; linarith only [sumLow,inv.2]
  have right := mul_le_mul (div_le_div_of_nonneg_right pw (by norm_num : (0:ℝ)≤2)) ru positiveR
    (div_nonneg (pow_nonneg (positive.trans last) _) (by norm_num))
  have rt : b.upper[H-1]!.upper^(k-2)/2*((groupCap k:ℝ)-1-(headMass b:ℝ))≤b.tail.upper := by
    simp only [tailTest,decide_eq_true_eq] at tail
    rw [←cast_qHi,←cast_qHi]
    exact_mod_cast tail
  simpa only [H,show ∀ j : ℕ,H+j+1=j+(H+1) by intro j; omega] using cmp.trans (right.trans rt)

end SPA.Global
