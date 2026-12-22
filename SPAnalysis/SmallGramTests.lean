module
public import SPAnalysis.FiveGramTests
import all SPAnalysis.FiveGramTests
public import GlobalChecks
import all GlobalChecks
@[expose] public section
set_option backward.do.legacy true


namespace SPA.Global
open ThreeBox
set_option maxRecDepth 8000

def gramStride (k : ℕ) := if k=3 then 10 else 1
def gramSpan (k : ℕ) := if k=3 then 12 else 8
def gramDim (k : ℕ) := if k=3 then 15 else 17
def smallTau (k : ℕ) := rat 1 (if k=3 then 2 else 10)
def smallRow (k : ℕ) (ds : Array Domain) (ts : Array ModeTables) (i : ℕ) : Option GramResult := do
  let b ← boundsGroup ds (i*gramStride k) (gramStride k)
  gramTest k b ts (qBound k) (smallTau k) b.left b.right

private def blockBody (k : ℕ) (ds : Array Domain) (ts : Array ModeTables) (i : ℕ) (s : Array GramResult) :
    Option (ForInStep (Array GramResult)) := do
  let b ← boundsGroup ds (i*gramStride k) (gramStride k)
  let row ← gramTest k b ts (qBound k) (smallTau k) b.left b.right
  return .yield (s.push row)

set_option maxHeartbeats 3000000 in
private theorem gram_run {k : ℕ} (hk : k=3 ∨ k=4) :
    gramFamily k=(do
      let ts ← fourierTables (gramSpan k) (gramDim k)
      let ds ← panelFamily k
      let rows ← forIn (m:=Option) [:ds.size/gramStride k] (#[] : Array GramResult) (blockBody k ds ts)
      return rows) := by
  rcases hk with h|h <;> subst k <;> rfl

private theorem bind_eq_some {o : Option α} {f : α → Option β} {z : β} (e : (o >>= f)=some z) :
    ∃ a,o=some a ∧ f a=some z := by
  cases o with
  | none => contradiction
  | some a => exact ⟨a,rfl,e⟩

structure SmallGramTests (k n : ℕ) where
  tables : Array ModeTables
  built : fourierTables (gramSpan k) (gramDim k)=some tables
  domains : Array Domain
  panels : panelFamily k=some domains
  groups : domains.size/gramStride k=n
  row : ∀ i<n, ∃ b r, boundsGroup domains (i*gramStride k) (gramStride k)=some b ∧
    Nonempty (GramTrace k b tables (qBound k) (smallTau k) b.left b.right r)

theorem small_test_witnesses {k n : ℕ} (hk : k=3 ∨ k=4)
    (pass : certifiedBlocks k n=true) : Nonempty (SmallGramTests k n) := by
  change ((gramFamily k).map Array.size == some n)=true at pass
  have num := LawfulBEq.eq_of_beq pass
  cases eg : gramFamily k with
  | none => rw [eg] at num; contradiction
  | some rs =>
    rw [eg] at num
    have sz : rs.size=n := Option.some.inj num
    rw [gram_run hk] at eg
    obtain ⟨ts,built,next⟩ := bind_eq_some eg
    obtain ⟨ds,panels,next⟩ := bind_eq_some next
    change (_ >>= pure)=some rs at next
    rw [bind_pure] at next
    let N := ds.size/gramStride k
    let step (i : ℕ) (s : Array GramResult) := (smallRow k ds ts i).map s.push
    have body : blockBody k ds ts = fun i s => (step i s).map ForInStep.yield := by
      funext i s
      cases eb : boundsGroup ds (i*gramStride k) (gramStride k) with
      | none => simp [blockBody,step,smallRow,eb]
      | some b =>
        cases et : gramTest k b ts (qBound k) (smallTau k) b.left b.right <;>
          simp [blockBody,step,smallRow,eb,et]
    let P (i : ℕ) (s : Array GramResult) := s.size=i ∧ ∀ j < i, (smallRow k ds ts j).isSome=true
    have inc (i : ℕ) (s v : Array GramResult) (hs : P i s) (hv : step i s=some v) : P (i+1) v := by
      cases er : smallRow k ds ts i with
      | none => simp [step,er] at hv
      | some r =>
        have eqn : s.push r=v := by simpa [step,er] using hv
        refine ⟨by rw [←eqn,Array.size_push,hs.1],?_⟩
        intro j hj
        by_cases prev : j < i
        · exact hs.2 j prev
        · simpa [show j=i by omega,er]
    rw [body,Std.Legacy.Range.forIn_eq_forIn_range'] at next
    have all := accepted_range P step inc 0 N #[] rs ⟨rfl,by simp⟩ (by simpa [N,Std.Legacy.Range.size] using next)
    have eqN : N=n := by have h := all.1; omega
    refine ⟨⟨ts,built,ds,panels,eqN,?_⟩⟩
    intro i hi
    have ok := all.2 i (by omega)
    obtain ⟨r,er⟩ := Option.isSome_iff_exists.mp ok
    obtain ⟨b,eb,et⟩ := bind_eq_some (show (_ >>= _)=some r from er)
    exact ⟨b,r,eb,accepted_gram_test et⟩

theorem three_checked_tests : Nonempty (SmallGramTests 3 4) :=
  small_test_witnesses (Or.inl rfl) three_four_gram_blocks
theorem four_checked_tests : Nonempty (SmallGramTests 4 16) :=
  small_test_witnesses (Or.inr rfl) four_sixteen_gram_blocks

theorem small_test_dimension {k : ℕ} (hk : k=3 ∨ k=4) {ts : Array ModeTables} {b : MomentBounds}
    {r : GramResult} (tr : GramTrace k b ts (qBound k) (smallTau k) b.left b.right r) :
    r.dim≤gramDim k := by
  have h := (positive_block_facts _ _ _ _ _ tr.block).2.2.1
  rw [tr.dimension]
  rcases hk with h₁|h₁ <;> subst k <;> simpa [activeSizeOK,gramDim] using (Bool.and_eq_true_iff.mp h).2

end SPA.Global
