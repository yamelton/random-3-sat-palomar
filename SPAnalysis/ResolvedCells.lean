module
public import SPAnalysis.GramAcceptance
import all SPAnalysis.GramAcceptance
public import SPAnalysis.MixedCell
import all SPAnalysis.MixedCell
@[expose] public section


noncomputable section
open MeasureTheory Set SurveyPropagation SurveyPropagation.Fourier
open scoped NNReal
namespace SPA.Global
open ThreeBox
set_option maxRecDepth 8000

/-- The input law satisfies the moment and tail bounds submitted to the checker. -/
structure MomentInput (k : ℕ) (b : MomentBounds) (x : SurveyPropagation.Law) where
  low : ℕ → ℝ
  high : ℕ → ℝ
  inverse : finiteInverse x
  head : ∀ i<headSize,b.lower[i]!.Contains (low i) ∧ b.upper[i]!.Contains (high i) ∧
    0≤low i ∧ low i≤SurveyPropagation.moment x (i+1) ∧ SurveyPropagation.moment x (i+1)≤high i
  tail : ∑' i, (SurveyPropagation.moment x (i+(headSize+1)))^(k-1)≤b.tail.upper

private theorem map_at [Inhabited α] [Inhabited β] (a : Array α) (f : α → β) {i : ℕ} (h : i<a.size) :
    (a.map f)[i]! = f a[i]! := by simp [getElem!_pos,Array.size_map,h]

theorem node_sums_at (tables : Array ModeTables) (caps : SpectralInput) {n j : ℕ}
    (hn : n<tables.size) (hj : j<tables[n]!.nodes.size) :
    ((nodeSums tables caps)[n]!)[j]! = nodeUpper caps tables[n]!.nodes[j]! := by
  rw [nodeSums,map_at _ _ hn,map_at _ _ hj]

private theorem cutoff_at {n T j : ℕ} (h : 4*T^2+n^2≤4*(headSize*(n+2)+1)) (jle : j≤mesh*T) :
    ((n:ℝ)/2)^2+((j:ℝ)/64)^2≤2*headSize*((n:ℝ)/2+1)+1 := by
  have num : 4*(T:ℝ)^2+(n:ℝ)^2≤4*((headSize:ℝ)*(n+2)+1) := by exact_mod_cast h
  have jl : (j:ℝ)≤64*T := by exact_mod_cast jle
  have sq := sq_le_sq' (show -(T:ℝ)≤(j:ℝ)/64 by have := Nat.cast_nonneg (α:=ℝ) j; have := Nat.cast_nonneg (α:=ℝ) T; linarith)
    (show (j:ℝ)/64≤T by linarith)
  nlinarith only [num,sq]

private theorem correction_valid {sn f wt : I} (good : ok (overNat (mul (sub sn f) wt) mesh)=true) : ok f=true := by
  by_contra h
  have cf : ¬f.lo≤f.hi := by intro p; exact h (decide_eq_true p)
  have bad : ok (neg f)=false := by apply decide_eq_false; change ¬ -f.hi ≤ -f.lo; omega
  have s : sub sn f=invalid := by simp [sub,add,bad]
  have invalid' : ok invalid=false := by decide
  simp only [s,mul,invalid',Bool.false_and,Bool.not_false,if_true,overNat] at good
  contradiction

theorem stored_mode_bound {k T d : ℕ} {b : MomentBounds} {tables : Array ModeTables}
    {sigma tau dr wr : I} {result : GramResult} (tr : GramTrace k b tables sigma tau dr wr result)
    (built : fourierTables T d=some tables) (hk : 0<k-1) (x : SurveyPropagation.Law) (hx : MomentInput k b x)
    (N n : ℕ) (small : N<9) (hn : N≤n) (t : ℝ) (ρ : ℝ≥0)
    {σ τ : ℝ} (t0 : 0≤τ) (st : τ<σ) (hs : sigma.Contains σ) (ht : tau.Contains τ)
    (hr : (scale dr k).Contains (2*(ρ:ℝ))) :
    resolventFactor σ τ (damping ρ (productLaw (k-1) hk x) n t)≤tr.zeroBounds[N]!.upper := by
  obtain ⟨_,len,table⟩ := fourier_tables_facts _ _ _ built
  have f := accepted_mode_table N T d _ (table N small)
  have zero : 0<tables[N]!.nodes.size := by rw [f.nodes]; omega
  have z := damping_zero_data ((tabulate_success _ _ _ tr.zeroTable).2 N (len ▸ small))
  rw [node_sums_at tables tr.caps (len ▸ small) zero] at z
  have cut := cutoff_at (j:=0) f.cutoff (Nat.zero_le _)
  rw [z.2.2.2.2]
  exact spectral_mode_upper k hk x hx.inverse b tr.caps tr.input hx.low hx.high hx.head hx.tail N n hn _
    (f.coefficient _ zero) (by simpa using cut) t ρ t0 st hs ht hr z.2.1

def dampingCell (sigma tau rate : I) (caps : SpectralInput) (values : Box) (j : ℕ) :=
  transformedDamping sigma tau rate (add (maxI values[j]! values[j+1]!) caps.meshError)

theorem stored_cell_bound {k T d : ℕ} {b : MomentBounds} {tables : Array ModeTables}
    {sigma tau dr wr : I} {result : GramResult} (tr : GramTrace k b tables sigma tau dr wr result)
    (built : fourierTables T d=some tables) (hk : 0<k-1) (x : SurveyPropagation.Law) (hx : MomentInput k b x)
    (n j : ℕ) (small : n<8) (cell : j<mesh*T) (t : ℝ) (inside : t ∈ Ioc ((j:ℝ)/mesh) ((j+1:ℕ)/(mesh:ℝ)))
    (ρ : ℝ≥0) {σ τ : ℝ} (t0 : 0≤τ) (st : τ<σ) (hs : sigma.Contains σ) (ht : tau.Contains τ)
    (hr : (scale dr k).Contains (2*(ρ:ℝ))) :
    let f := dampingCell sigma tau (scale dr k) tr.caps (nodeSums tables tr.caps)[n]! j
    ok f=true ∧ resolventFactor σ τ (damping ρ (productLaw (k-1) hk x) n t)≤f.upper := by
  obtain ⟨_,len,table⟩ := fourier_tables_facts _ _ _ built
  have n9 : n<9 := by omega
  have h := accepted_mode_table n T d _ (table n n9)
  have hn : n<tables.size := len ▸ n9
  have count : tables[n]!.nodes.size=mesh*T+1 := by simpa [show n≠8 by omega] using h.nodes
  have av := (h.regular (by omega)).2.1
  obtain ⟨_,_,_,terms⟩ := mode_term_data ((tabulate_success _ _ _ tr.modeTable).2 n small)
  have stored := cell_term_data (terms j (by simpa [av,modeAverages] using cell))
  have valid := stored.2.1
  rw [stored.1] at valid
  have validF := correction_valid valid
  refine ⟨validF,?_⟩
  have l : j<tables[n]!.nodes.size := by omega
  have r : j+1<tables[n]!.nodes.size := by omega
  unfold dampingCell
  have left := node_sums_at tables tr.caps hn l
  have right := node_sums_at tables tr.caps hn r
  rw [left,right] at validF ⊢
  exact spectral_cell_upper k hk x hx.inverse b tr.caps tr.input hx.low hx.high hx.head hx.tail n j _ _
    (h.coefficient j l) (h.coefficient (j+1) r) (by simpa using cutoff_at h.cutoff cell)
    t inside.1.le (by simpa [mesh] using inside.2) ρ t0 st hs ht hr validF

end SPA.Global
