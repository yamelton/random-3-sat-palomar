module
public import SPAnalysis.ThreeOmissions
import all SPAnalysis.ThreeOmissions
public import SPAnalysis.ColumnLoops
import all SPAnalysis.ColumnLoops
@[expose] public section


noncomputable section
namespace SPA.ThreeLeft
set_option maxRecDepth 8000
open RoundedBinomial
attribute [local irreducible] horizon

theorem raw_add {a w : I} {x v : ℝ} (ha : a.Contains (x*(G:ℝ))) (hw : w.Contains v) (z : ℤ) :
    (addRaw a w z).Contains ((x+v*(z:ℝ)/G)*G) := by
  have gp : (G:ℝ)≠0 := by unfold G; push_cast; positivity
  rw [add_mul,div_mul_cancel₀ _ gp]
  have endpoints (a b : ℤ) : ((a+z*b:ℤ):ℝ)/unit=(a:ℝ)/unit+(b:ℝ)/unit*(z:ℝ) := by push_cast; ring
  by_cases hn : z<0
  · simp only [addRaw,if_pos hn,I.Contains,I.lower,I.upper,endpoints]
    have neg : (z:ℝ)≤0 := by exact_mod_cast hn.le
    exact ⟨add_le_add ha.1 (mul_le_mul_of_nonpos_right hw.2 neg),add_le_add ha.2 (mul_le_mul_of_nonpos_right hw.1 neg)⟩
  · simp only [addRaw,if_neg hn,I.Contains,I.lower,I.upper,endpoints]
    have pos : 0≤(z:ℝ) := by exact_mod_cast le_of_not_gt hn
    exact ⟨add_le_add ha.1 (mul_le_mul_of_nonneg_right hw.1 pos),add_le_add ha.2 (mul_le_mul_of_nonneg_right hw.2 pos)⟩

private def numerator (n j i : ℕ) : ℤ := (value n j (i+1)).1*((i+1:ℕ):ℤ)

theorem column_at (n j L : ℕ) (w : I) (s : Array I) :
    (addColumn n j L w s).size=s.size ∧ ∀ i < s.size,(addColumn n j L w s)[i]! =
      if i < L then addRaw s[i]! w (numerator n j i) else s[i]! := by
  let P (b : ℕ) (v : (ℤ × ℤ) × Array I) := v.1=value n j b ∧ v.2.size=s.size ∧
    ∀ i < s.size,v.2[i]! = if i < b then addRaw s[i]! w (numerator n j i) else s[i]!
  let step (i : ℕ) (v : (ℤ × ℤ) × Array I) :=
    let c := RoundedBinomial.step n j (i+1) v.1.1 v.1.2
    (c,v.2.modify i fun a => addRaw a w (c.1*((i+1:ℕ):ℤ)))
  have p0 : P 0 ((G,0),s) := ⟨rfl,rfl,by simp⟩
  have next (b : ℕ) (_ : b<L) (v : (ℤ × ℤ) × Array I) (p : P b v) : P (b+1) (step b v) := by
    have tick : RoundedBinomial.step n j (b+1) v.1.1 v.1.2=value n j (b+1) := by rw [p.1]; rfl
    dsimp only [step,P]; rw [tick]
    refine ⟨rfl,by simp [p.2.1],?_⟩
    intro i hi
    let c := numerator n j b
    change (v.2.modify b (fun a => addRaw a w c))[i]! = _
    have h : i<v.2.size := p.2.1 ▸ hi
    have h' : i<(v.2.modify b (fun a => addRaw a w c)).size := by simpa using h
    rw [getElem!_pos _ i h',Array.getElem_modify h',←getElem!_pos v.2 i h,p.2.2 i hi]
    by_cases same : b=i
    · subst b; simp [c]
    · simp [same,show (i < b+1) ↔ i < b by omega]
  exact (bounded_range L P step _ p0 next).2

theorem column_contains (n j : ℕ) {s : Array I} (size : s.size=R) {values : ℕ → ℝ}
    (inc : ∀ i < R,s[i]!.Contains (values i*G)) {w : I} {v : ℝ} (hw : w.Contains v) :
    let out := addColumn n j (horizon n j w) w s
    out.size=R ∧ ∀ i < R,out[i]!.Contains ((values i+surrogate n j (i+1) w v)*G) := by
  have entry := column_at n j (horizon n j w) w s
  refine ⟨entry.1.trans size,?_⟩
  intro i hi
  rw [entry.2 i (size ▸ hi)]
  by_cases yes : i<horizon n j w
  · rw [if_pos yes,surrogate,if_pos (by omega : i+1≤horizon n j w)]
    have h := raw_add (inc i hi) hw (numerator n j i)
    convert h using 1
    dsimp only [numerator,approximateReal]; push_cast; ring
  · simpa [yes,surrogate,show ¬i+1≤horizon n j w by omega] using inc i hi

end SPA.ThreeLeft
