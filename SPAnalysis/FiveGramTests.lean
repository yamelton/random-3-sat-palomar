module
public import SPAnalysis.FiveGramInput
import all SPAnalysis.FiveGramInput
public import SPAnalysis.MixedGramIntegral
import all SPAnalysis.MixedGramIntegral
public import GlobalAudit
import all GlobalAudit
@[expose] public section


noncomputable section
namespace SPA.Global
open ThreeBox
set_option maxRecDepth 8000

def fiveSigma :=
  mul (qBound 5) (divPos (scale (mul boundsFive.left boundsFive.right) 4) (powI (add boundsFive.left boundsFive.right) 2))
def fiveTau := rat 1 50

structure FiveTests where
  tables : Array ModeTables
  built : fourierTables 8 14=some tables
  leftResult : GramResult
  rightResult : GramResult
  left : GramTrace 5 boundsFive tables fiveSigma fiveTau boundsFive.left boundsFive.left leftResult
  right : GramTrace 5 boundsFive tables fiveSigma fiveTau boundsFive.right boundsFive.right rightResult

private theorem option_bind_some {o : Option α} {f : α → Option β} {z : β} (e : (o >>= f)=some z) :
    ∃ a,o=some a ∧ f a=some z := by
  cases o with
  | none => contradiction
  | some a => exact ⟨a,rfl,e⟩

theorem five_test_witnesses (pass : certifiedBlocks 5 2=true) : Nonempty FiveTests := by
  change ((gramFamily 5).map Array.size == some 2)=true at pass
  have total := LawfulBEq.eq_of_beq pass
  cases eqn : gramFamily 5 with
  | none => rw [eqn] at total; contradiction
  | some rows =>
    change (do
      let ts ← fourierTables 8 14
      let left ← gramTest 5 boundsFive ts fiveSigma fiveTau boundsFive.left boundsFive.left
      let right ← gramTest 5 boundsFive ts fiveSigma fiveTau boundsFive.right boundsFive.right
      pure #[left,right])=some rows at eqn
    obtain ⟨ts,tsok,next⟩ := option_bind_some eqn
    obtain ⟨l,hl,next⟩ := option_bind_some next
    obtain ⟨r,hr,_⟩ := option_bind_some next
    obtain ⟨lt⟩ := accepted_gram_test hl
    obtain ⟨rt⟩ := accepted_gram_test hr
    exact ⟨⟨ts,tsok,l,r,lt,rt⟩⟩

theorem five_test_dimension {ts : Array ModeTables} {dr wr : I} {r : GramResult}
    (tr : GramTrace 5 boundsFive ts fiveSigma fiveTau dr wr r) : r.dim=14 := by
  have h := (positive_block_facts _ _ _ _ _ tr.block).2.2.1
  rw [tr.dimension]; exact LawfulBEq.eq_of_beq h

theorem five_test_matrix {ts : Array ModeTables} {dr wr : I} {r : GramResult}
    (built : fourierTables 8 14=some ts) (tr : GramTrace 5 boundsFive ts fiveSigma fiveTau dr wr r)
    {σ τ : ℝ} (hs : fiveSigma.Contains σ) (ht : fiveTau.Contains τ)
    (v : Fin tr.active.size → ℝ) (nz : v≠0) :
    (0:ℝ)<blockForm (fun i j : Fin tr.active.size =>
      realEntry tr.modes (fun n => physicalValues n tr.zeroBounds[n]!.upper tr.zeroBounds[8]!.upper)
        σ τ tr.zeroBounds[8]!.upper (fun i => tr.active[i]!.upper) (max i.val j.val) (min i.val j.val)) v :=
  physical_matrix_positive built tr (five_test_dimension tr).le hs ht v nz

end SPA.Global
