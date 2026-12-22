module
public import SPAnalysis.CheckedDamping
import all SPAnalysis.CheckedDamping
public import SPAnalysis.CheckedCellWeights
import all SPAnalysis.CheckedCellWeights
@[expose] public section


noncomputable section
open MeasureTheory SurveyPropagation SurveyPropagation.Fourier
open scoped NNReal
namespace SPA.Global

private theorem node_valid (c : CoeffNode) (caps : SpectralInput) : ok (nodeUpper caps c)=true :=
  decide_eq_true (le_of_eq (show (nodeUpper caps c).lo=(nodeUpper caps c).hi by rfl))

private theorem bad_damping (p q a : I) : transformedDamping p q a invalid=invalid := by
  have v : ok invalid=false := by decide
  have m0 : ThreeBox.minI zero invalid=invalid := by simp [ThreeBox.minI,v]
  have bad (s : I) : mul s invalid=invalid := by simp [mul,v]
  have bad' (s : I) : mul invalid s=invalid := by simp [mul,v]
  have e : expNeg invalid=invalid := rfl
  simp only [transformedDamping,m0,bad,e,divPos,bad']

/-- For a law enclosed by the input moment bounds, enclose the transformed
damping at every frequency throughout an actual 1/64 checker cell. -/
theorem spectral_cell_upper (k : ℕ) (hk : 0<k-1) (x : SurveyPropagation.Law) (hi : finiteInverse x)
    (b : MomentBounds) (caps : SpectralInput) (cs : spectralInput k b=some caps)
    (l u : ℕ → ℝ) (head : ∀ i<headSize, b.lower[i]!.Contains (l i) ∧ b.upper[i]!.Contains (u i) ∧
      0≤l i ∧ l i≤SurveyPropagation.moment x (i+1) ∧ SurveyPropagation.moment x (i+1)≤u i)
    (tail : ∑' i, (SurveyPropagation.moment x (i+(headSize+1)))^(k-1)≤b.tail.upper)
    (n j : ℕ) (c d : CoeffNode) (lc : coefficientNode n j=some c) (rc : coefficientNode n (j+1)=some d)
    (hb : ((n:ℝ)/2)^2+(((j:ℝ)+1)/64)^2≤2*headSize*((n:ℝ)/2+1)+1)
    (t : ℝ) (left : (j:ℝ)/64≤t) (right : t≤((j:ℝ)+1)/64)
    (rate : ℝ≥0) {p q a : I} {σ τ : ℝ} (t0 : 0≤τ) (st : τ<σ) (hs : p.Contains σ) (ht : q.Contains τ)
    (hr : a.Contains (2*(rate:ℝ)))
    (valid : ok (transformedDamping p q a (add (maxI (nodeUpper caps c) (nodeUpper caps d)) caps.meshError))=true) :
    resolventFactor σ τ (damping rate (productLaw (k-1) hk x) n t) ≤
      (transformedDamping p q a (add (maxI (nodeUpper caps c) (nodeUpper caps d)) caps.meshError)).upper := by
  obtain ⟨heads,tails,meshBound⟩ := spectralInput_correct hk b caps cs x hi l u head tail
  have hl := true_transform_node (k-1) n j hk x hi caps c lc (by
    have j0 : (0:ℝ)≤j := by positivity
    nlinarith only [hb,j0]) heads tails
  have hright := true_transform_node (k-1) n (j+1) hk x hi caps d rc (by simpa using hb) heads tails
  rw [Nat.cast_add_one] at hright
  have cl := transform_frequency_cell n (productLaw (k-1) hk x) (finiteInverse_productLaw _ hk x hi) left right (by linarith)
  have weight : (((j:ℝ)+1)/64-(j:ℝ)/64)^2/8 = 1/(8*64^2:ℝ) := by ring
  rw [weight,one_div_mul_eq_div] at cl
  let L := (nodeUpper caps c).upper
  let R := (nodeUpper caps d).upper
  have me : ok caps.meshError=true := by
    by_contra! bad
    have no : add (maxI (nodeUpper caps c) (nodeUpper caps d)) caps.meshError=invalid := by simp [add,bad]
    rw [no,bad_damping] at valid; contradiction
  have hm : caps.meshError.Contains caps.meshError.lower := ⟨le_rfl,(I.upper_mem me).1⟩
  have z := I.contains_add (I.contains_maxI (I.upper_mem (node_valid c caps)) (I.upper_mem (node_valid d caps))) hm
  apply transformed_upper rate (productLaw (k-1) hk x) n t t0 st hs ht hr z _ valid
  have ml : (∫ p,mark (node n ((j:ℝ)/64)) p ∂(productLaw (k-1) hk x:Measure Message)).re≤ L+1 := by linarith only [hl]
  have mr : (∫ p,mark (node n (((j:ℝ)+1)/64)) p ∂(productLaw (k-1) hk x:Measure Message)).re≤ R+1 := by linarith only [hright]
  have mx := max_le_max ml mr
  rw [max_add_add_right] at mx
  change _≤ max L R+caps.meshError.lower
  linarith only [cl,mx,meshBound]

/-- The checked zero-frequency upper endpoint controls every frequency
in the same mode and every higher mode. -/
theorem spectral_mode_upper (k : ℕ) (hk : 0<k-1) (x : SurveyPropagation.Law) (hi : finiteInverse x)
    (b : MomentBounds) (caps : SpectralInput) (cs : spectralInput k b=some caps)
    (l u : ℕ → ℝ) (head : ∀ i<headSize, b.lower[i]!.Contains (l i) ∧ b.upper[i]!.Contains (u i) ∧
      0≤l i ∧ l i≤SurveyPropagation.moment x (i+1) ∧ SurveyPropagation.moment x (i+1)≤u i)
    (tail : ∑' i, (SurveyPropagation.moment x (i+(headSize+1)))^(k-1)≤b.tail.upper)
    (N n : ℕ) (hn : N≤n) (c : CoeffNode) (hc : coefficientNode N 0=some c)
    (cut : ((N:ℝ)/2)^2≤2*headSize*((N:ℝ)/2+1)+1)
    (t : ℝ) (rate : ℝ≥0) {p q a : I} {σ τ : ℝ} (t0 : 0≤τ) (st : τ<σ)
    (hs : p.Contains σ) (ht : q.Contains τ) (hr : a.Contains (2*(rate:ℝ)))
    (valid : ok (transformedDamping p q a (nodeUpper caps c))=true) :
    resolventFactor σ τ (damping rate (productLaw (k-1) hk x) n t) ≤
      (transformedDamping p q a (nodeUpper caps c)).upper := by
  obtain ⟨heads,tails,_⟩ := spectralInput_correct hk b caps cs x hi l u head tail
  have h := true_transform_node (k-1) N 0 hk x hi caps c hc (by simpa using cut) heads tails
  let w := productLaw (k-1) hk x
  have z := transformed_upper rate w N 0 t0 st hs ht hr (I.upper_mem (node_valid c caps)) (by simpa [w] using h) valid
  exact (resolvent_mono t0 st (damping_tail rate w hn t) (damping_le_one rate w N 0)).trans z

/-- The nonnegative scalar retained by the code is a valid cell correction,
including when a nonpositive lower endpoint causes the cell to be skipped. -/
theorem correction_lower_bound {sn f weight : I} {s y v ω : ℝ} (hs : sn.Contains s)
    (hf : ok f=true) (hw : weight.Contains v) (vpos : 0<v) (vω : v≤ω)
    (fy : y≤f.upper) (sy : y≤ s) :
    let bound := overNat (mul (sub sn f) weight) mesh
    max 0 bound.lower ≤ (s-y)*ω/(mesh:ℝ) := by
  have enc := I.contains_overNat (I.contains_mul (I.contains_sub hs (I.upper_mem hf)) hw) (by decide : 0< mesh)
  apply max_le
  · exact div_nonneg (mul_nonneg (sub_nonneg.mpr sy) (vpos.le.trans vω)) (Nat.cast_nonneg _)
  · apply enc.1.trans
    apply div_le_div_of_nonneg_right _ (Nat.cast_nonneg _)
    exact mul_le_mul (by linarith) vω vpos.le (sub_nonneg.mpr sy)

/-- One update of a lower-triangular matrix entry in the cell loop.
The coefficient is zero when its rounded lower endpoint is nonpositive. -/
theorem add_cell_entry {entry bound r s : I} {E u v : ℝ} (he : entry.Contains E)
    (okB : ok bound=true) (hr : r.Contains u) (hs : s.Contains v) :
    (if bound.lo>0 then add entry (mul (mul (ThreeBox.lowerPt bound) r) s) else entry).Contains
      (E+max 0 bound.lower*u*v) := by
  by_cases h : 0<bound.lo
  · have h0 : 0≤bound.lower := div_nonneg (by exact_mod_cast h.le) I.unit_pos.le
    rw [if_pos h,max_eq_right h0]
    have low : (ThreeBox.lowerPt bound).Contains bound.lower := by
      simp [ThreeBox.lowerPt,okB,I.Contains,I.lower,I.upper]
    exact I.contains_add he (I.contains_mul (I.contains_mul low hr) hs)
  · have h0 : bound.lower≤0 := div_nonpos_of_nonpos_of_nonneg (by exact_mod_cast le_of_not_gt h) I.unit_pos.le
    simpa only [if_neg h,max_eq_left h0,zero_mul,add_zero] using he

end SPA.Global

