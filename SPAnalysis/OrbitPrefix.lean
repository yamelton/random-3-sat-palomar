module
public import CertifiedDecision
public import SPAnalysis.OrbitSecant
import all SPAnalysis.OrbitSecant
public meta import SPAnalysis.OrbitSecant
public import SPAnalysis.OrbitMeshTail
import all SPAnalysis.OrbitMeshTail
public meta import SPAnalysis.OrbitMeshTail
public import SPAnalysis.CommonInverse
import all SPAnalysis.CommonInverse
public meta import SPAnalysis.CommonInverse
public import GlobalAudit.Orbit
import all GlobalAudit.Orbit
public meta import GlobalAudit.Orbit
@[expose] public section


noncomputable section
open SurveyPropagation
namespace SPA.Global
open ThreeBox
set_option maxRecDepth 8000
open Finset

def denseCell (b : Box) (j : ℕ) := interpolated b (segments[j]!)

theorem prefix_enclosures {b : Box} {x : SurveyPropagation.Law} (hb : MomentBox b x)
    (m n : ℕ) (hn : n≤256) {a v : I} (run : orbitPrefix b m n=some (a,v)) :
    a.Contains (∑ j ∈ range n,(denseCell b j).lower) ∧
    v.Contains (∑ j ∈ range n,if j=0 then 0 else (denseCell b j).upper^m) := by
  induction n generalizing a v with
  | zero =>
    have e : (zero,zero)=(a,v) := Option.some.inj run
    cases e
    simp only [range_zero,sum_empty]
    exact ⟨by simpa [zero] using I.contains_whole 0,by simpa [zero] using I.contains_whole 0⟩
  | succ n ih =>
    cases e : orbitPrefix b m n with
    | none => simp [orbitPrefix,e] at run
    | some p =>
      rcases p with ⟨lo,hi⟩
      have prev := ih (by omega) e
      let cell := denseCell b n
      have c := orbit_interpolation hb ⟨n,by omega⟩
      have valid : ok cell=true := I.valid_of_contains c
      have lo' := I.contains_add prev.1 (endpoint_lower cell valid)
      have hi' := I.contains_add prev.2 (I.contains_powI (endpoint_upper cell valid) m)
      rw [orbitPrefix,e] at run
      change ((guard ((ok cell && decide (0≤cell.lo))=true) : Option Unit) >>= fun _ =>
          some (add lo (lowerPt cell),if n>0 then add hi (powI (upperPt cell) m) else hi))=some (a,v) at run
      by_cases checked : (ok cell && decide (0≤cell.lo))=true
      · simp only [guard,if_pos checked,pure_bind,Option.some.injEq] at run
        obtain ⟨rfl,rfl⟩ := Prod.mk.inj run
        rw [sum_range_succ,sum_range_succ]
        refine ⟨lo',?_⟩
        by_cases nz : n=0
        · subst n; simpa using prev.2
        · simpa only [if_pos (Nat.pos_of_ne_zero nz),if_neg nz] using hi'
      · simp [guard,checked] at run

/-- Bound the true infinite warning tail using the dense lower endpoints
and the upper endpoint of the last sparse moment. -/
theorem orbit_tail_budget {k : ℕ} (hk : 2 < k) {x : SurveyPropagation.Law} (inv : finiteInverse x)
    {C : ℝ} (cap : inverseMoment x≤C) {b : Box} (hb : MomentBox b x) :
    (SurveyPropagation.moment x 256)^(k-2)/2*(inverseMoment x-∑ j ∈ range (256+1),SurveyPropagation.moment x j) ≤
      (b[63]!).upper^(k-2)/2*(C-1-∑ j ∈ range 256,(denseCell b j).lower) := by
  have low : (∑ j ∈ range 256,(denseCell b j).lower)≤∑ j ∈ range 256,SurveyPropagation.moment x (j+1) :=
    sum_le_sum fun j hj => (orbit_interpolation hb ⟨j,mem_range.mp hj⟩).1
  change (∑ j ∈ range 256,(denseCell b j).lower)≤∑ j ∈ range 256,SurveyPropagation.moment x (j+1) at low
  have last : SurveyPropagation.moment x 256≤(b[63]!).upper := by
    have ord : orders[63]! = (256:ℕ) := by record_decision
    simpa only [ord] using (hb 63 (by decide)).2
  have head : (∑ j ∈ range (256+1),SurveyPropagation.moment x j)=1+∑ j ∈ range 256,SurveyPropagation.moment x (j+1) := by
    rw [sum_range_succ',show SurveyPropagation.moment x 0=1 by simp [SurveyPropagation.moment],add_comm]
  apply mul_le_mul (div_le_div_of_nonneg_right (pow_le_pow_left₀ (moment_nonneg x 256) last _) (by norm_num))
  · rw [head]; linarith only [cap,low]
  · exact sub_nonneg.mpr (moment_head_le_inverse x inv _)
  · exact div_nonneg (pow_nonneg ((moment_nonneg _ _).trans last) _) (by norm_num)

theorem orbit_tail_bound {k : ℕ} (hk : 2 < k) {x : SurveyPropagation.Law} (inv : finiteInverse x)
    {C : ℝ} (cap : inverseMoment x≤C) {b : Box} (hb : MomentBox b x) :
    (∑' j : ℕ,(SurveyPropagation.moment x (256+j+1))^(k-1)) ≤
      (b[63]!).upper^(k-2)/2*(C-1-∑ j ∈ range 256,(denseCell b j).lower) := by
  have T := power_tail x inv 256 (k-3)
  rw [show k-3+2=k-1 by omega,show k-3+1=k-2 by omega] at T
  exact T.trans (orbit_tail_budget hk inv cap hb)

/-- Orders two through 256 and the infinite remainder control the positive
field exponent used in both the inverse recursion and the Fourier grid. -/
theorem orbit_warning_sum {k : ℕ} (hk : 2 < k) {x : SurveyPropagation.Law} (inv : finiteInverse x)
    {b : Box} (hb : MomentBox b x) {T : ℝ} (tail : (∑' j : ℕ,(SurveyPropagation.moment x (256+j+1))^(k-1))≤T) :
    Common.warningTail k x≤(∑ j ∈ range 256,if j=0 then 0 else (denseCell b j).upper^(k-1))+T := by
  let v (j : ℕ) := (SurveyPropagation.moment x (j+2))^(k-1)
  have all := (warning_tail (k-1) (by omega) x inv).summable.sum_add_tsum_nat_add 255
  change (∑ j ∈ range 255,v j)+(∑' i,v (i+255))=Common.warningTail k x at all
  rw [←all]
  rw [sum_range_succ' (fun j : ℕ => if j=0 then (0:ℝ) else (denseCell b j).upper^(k-1)) 255]
  simp only [Nat.add_one_ne_zero,if_false,if_true,add_zero]
  apply add_le_add
  · apply sum_le_sum; intro j hj
    have h := (orbit_interpolation hb ⟨j+1,by have := mem_range.mp hj; omega⟩).2
    exact pow_le_pow_left₀ (moment_nonneg x _) h _
  · simpa only [v,show ∀ i : ℕ,i+255+2=256+i+1 by omega] using tail

end SPA.Global
