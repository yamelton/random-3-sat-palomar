module
public import CertifiedDecision
public import SPAnalysis.OrbitRows
import all SPAnalysis.OrbitRows
public meta import SPAnalysis.OrbitRows
public import SPAnalysis.OrbitSecant
import all SPAnalysis.OrbitSecant
public meta import SPAnalysis.OrbitSecant
@[expose] public section


namespace SPA.Global
set_option maxRecDepth 8000
set_option maxHeartbeats 1600000
open ThreeBox SurveyPropagation

private def slackStep (outer inner : Box) (i : ℕ) (s : ℤ) :=
  min (if inner[i]!.lo>0 then min s (outer[i]!.lo-inner[i]!.lo) else s) (inner[i]!.hi-outer[i]!.hi)

theorem slack_coords {outer inner : Box} (i : ℕ) (hi : i < outer.size) :
    (membershipSlack outer inner).lo≤ inner[i]!.hi-outer[i]!.hi ∧
    (0< inner[i]!.lo → (membershipSlack outer inner).lo≤outer[i]!.lo-inner[i]!.lo) := by
  let P (j : ℕ) (s : ℤ) := ∀ r < j,s≤ inner[r]!.hi-outer[r]!.hi ∧ (0< inner[r]!.lo → s≤outer[r]!.lo-inner[r]!.lo)
  have dec (j s) : slackStep outer inner j s≤s := by
    unfold slackStep
    split <;> exact (min_le_left _ _).trans (by first | exact min_le_left _ _ | rfl)
  have step (j : ℕ) (s : ℤ) (old : P j s) : P (j+1) (slackStep outer inner j s) := by
    intro r hr
    by_cases h : r < j
    · exact ⟨(dec _ _).trans (old r h).1,fun b => (dec _ _).trans ((old r h).2 b)⟩
    · obtain rfl : r=j := by omega
      exact ⟨min_le_right _ _,fun hlo => by simp only [slackStep,if_pos hlo]; exact (min_le_left _ _).trans (min_le_right _ _)⟩
  have rep : (membershipSlack outer inner).lo=forIn (m:=Id) [:outer.size] unit
      (fun j s => .yield (slackStep outer inner j s)) := by
    let f (j : ℕ) (s : ℤ) : Id (ForInStep ℤ) := if inner[j]!.lo>0 then
        .yield (min (min s (outer[j]!.lo-inner[j]!.lo)) (inner[j]!.hi-outer[j]!.hi)) else
        .yield (min s (inner[j]!.hi-outer[j]!.hi))
    change forIn (m:=Id) [:outer.size] unit f = _
    have eqn : f=fun j s => ForInStep.yield (slackStep outer inner j s) := by
      funext j s; by_cases h : inner[j]!.lo>0 <;> simp [f,slackStep,h]
    rw [eqn]
  rw [rep,Std.Legacy.Range.forIn_eq_forIn_range']
  have h := I.nat_range_invariant P _ step 0 outer.size unit (by simp [P])
  simpa [Std.Legacy.Range.size] using h i (by omega)

def startBox := orders.map fun h => rat 1 (2^h)

noncomputable section
private theorem dirac_row (vs : Array ℕ) (i : ℕ) (hi : i < vs.size) :
    ((vs.map (fun h => rat 1 (2^h)))[i]!).Contains (SurveyPropagation.moment initial vs[i]!) := by
  rw [getElem!_pos _ i (by rw [Array.size_map]; exact hi),Array.getElem_map,←getElem!_pos vs i hi,initial_moment]
  generalize vs[i]! = n
  simpa only [div_pow,one_pow,Int.cast_pow,Int.cast_one,Int.cast_ofNat] using I.contains_rat 1 ((2:ℤ)^n) (pow_pos (by decide) n)

theorem start_contains : MomentBox startBox initial := by
  intro i hi
  have sz : orders.size=64 := by record_decision
  exact dirac_row orders i (by simpa only [sz] using hi)

private theorem extract_bind {a : Option α} {g : α → Option β} {v : β}
    (h : (a >>= g)=some v) : ∃ z,a=some z ∧ g z=some v := by
  cases a with | none => contradiction | some z => exact ⟨z,rfl,h⟩

/-- Specialize the partial-fold invariant to a range starting at zero. -/
private theorem accepted_list_range {S : Type} (Q : ℕ → S → Prop)
    (step : ℕ → S → Option S)
    (advance : ∀ i s t, Q i s → step i s = some t → Q (i+1) t)
    (n : ℕ) (s out : S) (base : Q 0 s)
    (ok : forIn (m:=Option)
      (List.range' ([:n] : Std.Range).start ([:n] : Std.Range).size ([:n] : Std.Range).step)
      s (fun i t => (step i t).map ForInStep.yield) = some out) : Q n out := by
  have size_eq : ([:n] : Std.Range).size = n := by
    change (n - 0 + 1 - 1) / 1 = n
    rw [Nat.sub_zero, Nat.add_sub_cancel, Nat.div_one]
  rw [size_eq] at ok
  have result : Q (0+n) out := accepted_range Q step advance 0 n s out base ok
  exact (Nat.zero_add n) ▸ result

/-- Sound propagation of one-step enclosures lifts to the exact number of
ordinary iterates in the numerical trace. The two successful slack tests
refer to the full box image and to the last ordinary iterate respectively. -/
theorem orbit_trace {M : OrbitMatrices} {d : Domain} {r : OrbitResult}
    (accept : panelOrbit M d=some r) (P : ℕ → Box → Prop) (start : P 0 startBox)
    (oneStep : ∀ j b o v, P j b → orbitImage M d b=some (o,v) → P (j+1) o) :
    ∃ full iv last,orbitImage M d d.box=some (full,iv) ∧
      0<(membershipSlack full d.inner).lo ∧ P d.entry last ∧ 0<(membershipSlack last d.inner).lo := by
  unfold panelOrbit at accept
  obtain ⟨⟨full,iv⟩,first,after⟩ := extract_bind accept
  obtain ⟨_,g,afterLoop⟩ := extract_bind after
  let v := rat (if d.k=3 then 6 else 19) (10^7)
  have g1 : below v (membershipSlack full d.inner)=true := by
    by_contra h
    change guard (below v (membershipSlack full d.inner)=true)=some _ at g
    simp [guard,h] at g
  obtain ⟨pair,loop,afterFinal⟩ := extract_bind afterLoop
  obtain ⟨_,g2,_⟩ := extract_bind afterFinal
  let step (j : ℕ) (s : MProd I Box) := (orbitImage M d s.snd).map (fun o => MProd.mk (maxI s.fst o.2) o.1)
  let Q (j : ℕ) (s : MProd I Box) := P j s.snd
  have way : forIn (m:=Option) [:d.entry] (MProd.mk iv startBox)
      (fun j s => (step j s).map ForInStep.yield)=some pair := by
    let f (j : ℕ) (s : MProd I Box) := do
      let (b,z) ← orbitImage M d s.snd
      return ForInStep.yield (MProd.mk (maxI s.fst z) b)
    change forIn (m:=Option) [:d.entry] (MProd.mk iv startBox) f=some pair at loop
    have eqf : f=fun j s => (step j s).map ForInStep.yield := by
      funext j s
      cases h : orbitImage M d s.snd with
      | none => simp [step,f,h]
      | some p => rcases p with ⟨b,z⟩; simp [step,f,h]
    rwa [←eqf]
  rw [Std.Legacy.Range.forIn_eq_forIn_range'] at way
  have advance (j : ℕ) (s t : MProd I Box) (prev : Q j s) (hs : step j s=some t) : Q (j+1) t := by
    cases e : orbitImage M d s.snd with
    | none => simp [step,e] at hs
    | some p =>
      rcases p with ⟨o,v'⟩
      have hst : MProd.mk (maxI s.fst v') o=t := by simpa [step,e] using hs
      exact hst ▸ oneStep j s.snd o v' prev e
  have base : Q 0 (MProd.mk iv startBox) := by
    dsimp only [Q]
    exact start
  clear accept after afterLoop afterFinal g loop
  have last : Q d.entry pair :=
    @accepted_list_range (MProd I Box) Q step advance d.entry (MProd.mk iv startBox) pair base way
  have gfinal : below (rat 1 (10^8)) (membershipSlack pair.snd d.inner)=true := by
    by_contra h
    simp [guard] at g2
    exact h g2.1
  have low (q s : I) (hq : 0≤q.hi) (pass : below q s=true) : 0<s.lo := by
    simp only [below,Bool.and_eq_true,decide_eq_true_eq] at pass; omega
  have vp : 0≤v.hi := by
    by_cases h : d.k=3
    · simpa only [v,if_pos h] using (show 0≤(rat 6 (10^7)).hi by record_decision)
    · simpa only [v,if_neg h] using (show 0≤(rat 19 (10^7)).hi by record_decision)
  refine ⟨full,iv,pair.snd,first,low v _ vp g1,?_,low (rat 1 (10^8)) _ (by record_decision) gfinal⟩
  exact last

end
end SPA.Global
