module
public import SPAnalysis.CheckedMatrix
import all SPAnalysis.CheckedMatrix
@[expose] public section


noncomputable section
open MeasureTheory Set SurveyPropagation.Fourier
namespace SPA.Global
open ThreeBox
set_option maxRecDepth 8000

/-- The low-mode Gram integrals and unweighted cell means in the comparison matrix. -/
def physicalValues (n : ℕ) (sn base : ℝ) : ModeValues where
  difference := sn-base
  gram r c := ∫ t in Ioi (0:ℝ), (coefficient (node n t) (r+1)).re*
    (coefficient (node n t) (c+1)).re*density n t
  average j r := (mesh:ℝ)*∫ t in ((j:ℝ)/mesh)..((j+1:ℕ)/(mesh:ℝ)),gramFeature n (r+1) t

theorem fourier_tables_facts (T d : ℕ) (tables : Array ModeTables)
    (built : fourierTables T d=some tables) :
    (0<T ∧ T≤12 ∧ 0<d ∧ d≤ maxDim) ∧ tables.size=9 ∧
    ∀ n<9, modeTables n T d=some tables[n]! := by
  by_cases good : (decide (0<T) && decide (T≤12) && decide (0<d) && decide (d≤ maxDim))=true
  · have h : tabulateM 9 (fun n => modeTables n T d)=some tables := by
      simpa only [fourierTables,good,guard_true,pure_bind] using! built
    exact ⟨by simpa [Bool.and_eq_true,and_assoc] using good,tabulate_success _ _ _ h⟩
  · simp only [fourierTables,good] at built
    contradiction

def rawCellBound (sigma tau rate sn meshError : I) (t : ModeTables) (values : Box) (j : ℕ) : I :=
  overNat (mul (sub sn (transformedDamping sigma tau rate (add (maxI values[j]! values[j+1]!) meshError))) t.weight[j]!) mesh

theorem cell_term_data {sigma tau rate sn meshError : I} {t : ModeTables} {values : Box} {j : ℕ} {cell : CellTerm}
    (got : cellTerm sigma tau rate sn meshError t values j=some cell) :
    cell.bound=rawCellBound sigma tau rate sn meshError t values j ∧
      ok cell.bound=true ∧ cell.row=t.averages[j]! := by
  let w := rawCellBound sigma tau rate sn meshError t values j
  change (do guard (ok w=true); pure (⟨w,t.averages[j]!⟩:CellTerm))=some cell at got
  by_cases good : ok w=true
  · have e : (⟨w,t.averages[j]!⟩:CellTerm)=cell := by
      simp only [good,guard_true,pure_bind] at got
      exact Option.some.inj got
    subst cell; exact ⟨rfl,good,rfl⟩
  · simp [good] at got

theorem mode_term_data {sigma tau rate sn base meshError : I} {t : ModeTables} {values : Box} {m : ModeTerm}
    (got : modeTerm sigma tau rate sn base meshError t values=some m) :
    m.diff=sub sn base ∧ m.gram=t.gram ∧ m.cells.size=t.averages.size ∧
      ∀ j<t.averages.size,cellTerm sigma tau rate sn meshError t values j=some m.cells[j]! := by
  cases eqn : tabulateM t.averages.size (cellTerm sigma tau rate sn meshError t values) with
  | none => simp [modeTerm,eqn] at got
  | some cs =>
    have e : (⟨sub sn base,t.gram,cs⟩:ModeTerm)=m := by
      simp only [modeTerm,eqn] at got
      exact Option.some.inj got
    subst m; exact ⟨rfl,rfl,tabulate_success _ _ _ eqn⟩

theorem physical_mode_entries {n T d dim : ℕ} {t : ModeTables} (built : modeTables n T d=some t)
    (low : n≠8) (size : dim≤d) {sigma tau rate sn base meshError : I} {values : Box} {m : ModeTerm}
    (got : modeTerm sigma tau rate sn base meshError t values=some m)
    {snR baseR : ℝ} (hs : sn.Contains snR) (hb : base.Contains baseR) :
    ModeEncloses m (physicalValues n snR baseR) dim := by
  obtain ⟨diff,gram,sz,cell⟩ := mode_term_data got
  obtain ⟨_,av,_,_,_⟩ := (accepted_mode_table n T d t built).regular low
  have count : t.averages.size=mesh*T := by simp [av,modeAverages]
  refine ⟨diff ▸ I.contains_sub hs hb,?_,?_,?_⟩
  · intro r hr c hc; rw [gram]
    exact table_gram n T d t built low ⟨r,hr.trans_le size⟩ ⟨c,hc.trans_lt (hr.trans_le size)⟩ hc
  · intro j hj; exact (cell_term_data (cell j (sz ▸ hj))).2.1
  · intro j hj r hr; rw [(cell_term_data (cell j (sz ▸ hj))).2.2]
    exact table_average n T d t built low ⟨r,hr.trans_le size⟩ j (count ▸ sz ▸ hj)

end SPA.Global
