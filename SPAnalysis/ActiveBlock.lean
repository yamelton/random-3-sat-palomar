module
public import SPAnalysis.CheckerTables
import all SPAnalysis.CheckerTables
public import SPAnalysis.CheckedDamping
import all SPAnalysis.CheckedDamping
@[expose] public section


noncomputable section
namespace SPA.Global
open ThreeBox
set_option maxRecDepth 8000

structure ActiveFacts (w : ℕ → I) (n : ℕ) (s : Box) : Prop where
  size : s.size≤n
  valid : ∀ i<n,ok (w i)=true
  kept : ∀ i<s.size, s[i]! = upperPt (w i) ∧ 0<(w i).hi
  skipped : ∀ i, s.size ≤ i → i < n → (w i).hi ≤ 0

private theorem extend_sound (w : ℕ → I) (i : ℕ) (s t : Box)
    (hs : ActiveFacts w i s) (ht : extendActive w i s=some t) : ActiveFacts w (i+1) t := by
  by_cases v : ok (w i)=true
  · by_cases p : (w i).hi>0
    · by_cases eqn : i=s.size
      · have f : s.push (upperPt (w i))=t := by
          simp only [extendActive,v,guard_true,pure_bind,if_pos p,show guard (f:=Option) (i=s.size)=pure () by simp [eqn]] at ht
          exact Option.some.inj ht
        subst t; refine ⟨by simp [eqn],?_,?_,?_⟩
        · intro j hj; by_cases lt : j < i
          · exact hs.valid j lt
          · rwa [show j=i by omega]
        · intro j hj
          have sz : (s.push (upperPt (w i))).size=i+1 := by simp [eqn]
          by_cases lt : j<s.size
          · rw [getElem!_pos (s.push (upperPt (w i))) j hj,Array.getElem_push_lt lt,←getElem!_pos s j lt]; exact hs.kept j lt
          · have ej : j=s.size := by omega
            subst j; rw [getElem!_pos (s.push (upperPt (w i))) s.size hj,Array.getElem_push_eq,←eqn]; exact ⟨rfl,p⟩
        · intro j hj jn
          rw [Array.size_push,←eqn] at hj; omega
      · simp [extendActive,v,p,eqn] at ht
    · have e : s=t := by simpa [extendActive,v,p] using ht
      subst t; refine ⟨hs.size.trans (Nat.le_succ _),?_,hs.kept,?_⟩
      · intro j hj; by_cases lt : j < i
        · exact hs.valid j lt
        · rwa [show j=i by omega]
      · intro j js jn; by_cases lt : j < i
        · exact hs.skipped j js lt
        · rw [show j=i by omega]; omega
  · simp [extendActive,v] at ht

theorem positive_block_facts (k : ℕ) (b : MomentBounds) (A tau : I) (out : Box)
    (got : positiveBlock k b A tau=some out) :
    atMost (mul A (powI (overNat (sub b.cap one) (2*(headSize+1))) (k-2))) tau=true ∧
      ActiveFacts (excessBox k b A tau) headSize out ∧ activeSizeOK k out.size=true ∧ out.size≤ maxDim := by
  let w := excessBox k b A tau
  let body (i : ℕ) (s : Box) := (extendActive w i s).map ForInStep.yield
  let test := atMost (mul A (powI (overNat (sub b.cap one) (2*(headSize+1))) (k-2))) tau
  have repr : positiveBlock k b A tau = (do
      guard (test=true)
      let s ← forIn (m:=Option) [:headSize] (#[]:Box) body
      guard (activeSizeOK k s.size=true)
      return s) := by
    rfl
  rw [repr] at got
  by_cases t : test=true
  · cases eqn : forIn (m:=Option) [:headSize] (#[]:Box) body with
    | none => simp [t,eqn] at got
    | some s =>
      by_cases good : activeSizeOK k s.size=true
      · have e : s=out := by simpa [t,eqn,good] using got
        subst out; refine ⟨t,?_,good,?_⟩
        · rw [Std.Legacy.Range.forIn_eq_forIn_range'] at eqn
          have start : ActiveFacts w 0 #[] := ⟨le_rfl,by simp,by simp,by simp⟩
          exact accepted_range (ActiveFacts w) (extendActive w) (extend_sound w) 0 headSize _ s start (by simpa [body,Std.Legacy.Range.size] using eqn)
        · unfold activeSizeOK at good; split at good <;> simp_all [maxDim] <;> omega
      · simp [t,eqn,good] at got
  · simp [t] at got

end SPA.Global

