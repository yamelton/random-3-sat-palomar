module
public import SPAnalysis.CisTaylor
import all SPAnalysis.CisTaylor
@[expose] public section


noncomputable section
open scoped BigOperators
namespace SPA
open Trig
set_option maxRecDepth 8000

private abbrev CS := MProd I (MProd I (MProd I I))
private def cisStep (u : I) (i : ℕ) (s : CS) : CS :=
  let cv := overNat (mul s.2.1 u) ((2*i-1)*(2*i))
  let sv := overNat (mul s.2.2.2 u) ((2*i)*(2*i+1))
  ⟨add s.1 cv,cv,add s.2.2.1 sv,sv⟩
private def cisSums (a : I) : CS :=
  forIn (m:=Id) [1:51] (⟨one,one,a,a⟩ : CS) (fun i s => .yield (cisStep (neg (mul a a)) i s))

private theorem cis_repr (a : I) : cisUnit a =
    (if (!ok a || decide ((absI a).hi>unit))=true then ⟨invalid,invalid⟩
     else ⟨widenUnits (cisSums a).1 1,widenUnits (cisSums a).2.2.1 1⟩) := rfl

theorem cis_of_bound {a : I} {x : ℝ} (hx : a.Contains x) (bound : (absI a).hi≤unit) :
    (cisUnit a).re.Contains (Real.cos x) ∧ (cisUnit a).im.Contains (Real.sin x) := by
  have bad : ¬(!ok a || decide ((absI a).hi>unit))=true := by simp [I.valid_of_contains hx,not_lt.mpr bound]
  have bx : |x|≤1 := (I.contains_absI hx).2.trans ((div_le_one I.unit_pos).mpr (by exact_mod_cast bound))
  let P (i : ℕ) (s : CS) := 0 < i ∧ s.1.Contains (∑ j ∈ Finset.range i,cosineTerm x j) ∧
    s.2.1.Contains (cosineTerm x (i-1)) ∧ s.2.2.1.Contains (∑ j ∈ Finset.range i,sineTerm x j) ∧
    s.2.2.2.Contains (sineTerm x (i-1))
  have oo : one.Contains 1 := by simpa [one] using I.contains_whole 1
  have init : P 1 ⟨one,one,a,a⟩ := by simpa [P,Trig.cosineTerm,Trig.sineTerm] using! And.intro oo hx
  have step (i : ℕ) (s : CS) (p : P i s) : P (i+1) (cisStep (neg (mul a a)) i s) := by
    obtain ⟨hi,c,cv,t,tv⟩ := p
    obtain ⟨j,rfl⟩ := Nat.exists_eq_succ_of_ne_zero hi.ne'
    have u := I.contains_neg (I.contains_mul hx hx)
    have even : (overNat (mul s.2.1 (neg (mul a a))) ((2*(j+1)-1)*(2*(j+1)))).Contains (cosineTerm x (j+1)) := by
      rw [cosine_step,show 2*(j+1)-1=2*j+1 by omega,show 2*(j+1)=2*j+2 by omega]
      exact I.contains_overNat (I.contains_mul cv u) (by positivity)
    have odd : (overNat (mul s.2.2.2 (neg (mul a a))) ((2*(j+1))*(2*(j+1)+1))).Contains (sineTerm x (j+1)) := by
      rw [sine_step,show 2*(j+1)+1=2*j+3 by omega,show 2*(j+1)=2*j+2 by omega]
      exact I.contains_overNat (I.contains_mul tv u) (by positivity)
    refine ⟨by omega,?_,even,?_,odd⟩
    · rw [Finset.sum_range_succ]; exact I.contains_add c even
    · rw [Finset.sum_range_succ]; exact I.contains_add t odd
  have sums : P 51 (cisSums a) := by
    unfold cisSums; rw [Std.Legacy.Range.forIn_eq_forIn_range']
    exact I.nat_range_invariant P _ step 1 50 _ init
  rw [cis_repr,if_neg bad]
  obtain ⟨ec,es⟩ := cis_error bx
  exact ⟨I.contains_widen sums.2.1 1 (by simpa using ec),I.contains_widen sums.2.2.2.1 1 (by simpa using es)⟩

theorem contains_cisUnit {a : I} {x : ℝ} (hx : a.Contains x) (good : ok (cisUnit a).re=true) :
    (cisUnit a).re.Contains (Real.cos x) ∧ (cisUnit a).im.Contains (Real.sin x) := by
  by_cases bad : (!ok a || decide ((absI a).hi>unit))=true
  · rw [cis_repr,if_pos bad] at good; contradiction
  exact cis_of_bound hx (by simpa [I.valid_of_contains hx] using bad)

end SPA
