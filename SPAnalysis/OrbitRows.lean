module
public import SPAnalysis.SmallGramTests
import all SPAnalysis.SmallGramTests
public import SPAnalysis.DensityPanels
import all SPAnalysis.DensityPanels
@[expose] public section


namespace SPA.Global
open ThreeBox SurveyPropagation

private theorem some_bind {a : Option α} {g : α → Option β} {v : β}
    (h : (a >>= g)=some v) : ∃ z,a=some z ∧ g z=some v := by
  cases a with | none => contradiction | some z => exact ⟨z,rfl,h⟩

/-- Extract every accepted panel and its actual success receipt from the
original numerical run, with the matrix construction shared across the rows. -/
theorem checked_orbit_rows {k N depth : ℕ} (pass : certifiedOrbits k N depth=true) :
    ∃ ds ms,panelFamily k=some ds ∧ orbitMatrices=some ms ∧
      ∀ i < N, ∃ row,panelOrbit ms ds[i]! = some row := by
  cases e : orbitGroup k 0 N with
  | none => simp [certifiedOrbits,e] at pass
  | some rows =>
    unfold orbitGroup at e
    obtain ⟨ds,dsok,z⟩ := some_bind e
    obtain ⟨_,_,afterGuard⟩ := some_bind z
    obtain ⟨ms,msok,next⟩ := some_bind afterGuard
    let step (i : ℕ) (s : Array OrbitResult) := (panelOrbit ms ds[i]!).map s.push
    let g (i : ℕ) (s : Array OrbitResult) := (step i s).map ForInStep.yield
    have run : forIn (m:=Option) [0:0+N] #[] g=some rows := by
      let f (i : ℕ) (s : Array OrbitResult) := panelOrbit ms ds[i]! >>= fun v => some (ForInStep.yield (s.push v))
      change (forIn (m:=Option) [0:0+N] #[] f >>= pure)=some rows at next
      rw [bind_pure] at next
      have fg : f=g := by funext i s; cases h : panelOrbit ms ds[i]! <;> simp [f,g,step,h]
      rwa [←fg]
    let P (i : ℕ) (_ : Array OrbitResult) := ∀ j < i,(panelOrbit ms ds[j]!).isSome=true
    have inc (i : ℕ) (s v : Array OrbitResult) (hs : P i s) (hv : step i s=some v) : P (i+1) v := by
      cases h : panelOrbit ms ds[i]! with
      | none => simp [step,h] at hv
      | some r =>
        intro j hj
        by_cases lower : j < i
        · exact hs j lower
        · simpa [show j=i by omega,h]
    rw [Std.Legacy.Range.forIn_eq_forIn_range'] at run
    have all := accepted_range P step inc 0 N #[] rows (by simp [P]) (by simpa [Std.Legacy.Range.size,g] using run)
    exact ⟨ds,ms,dsok,msok,fun i hi => Option.isSome_iff_exists.mp (all i (by omega))⟩

theorem small_orbit_rows {k : ℕ} (hk : k=3 ∨ k=4) :
    ∃ ds ms,panelFamily k=some ds ∧ orbitMatrices=some ms ∧
      ∀ i : Fin (panelCount k), ∃ r,panelOrbit ms ds[i.val]! = some r := by
  rcases hk with rfl|rfl
  · obtain ⟨ds,ms,d,m,h⟩ := checked_orbit_rows three_entry_and_invariance
    exact ⟨ds,ms,d,m,fun i => h i.val i.isLt⟩
  · obtain ⟨ds,ms,d,m,h⟩ := checked_orbit_rows four_entry_and_invariance
    exact ⟨ds,ms,d,m,fun i => h i.val i.isLt⟩

end SPA.Global
