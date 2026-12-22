module
public import SPAnalysis.CheckerTables
import all SPAnalysis.CheckerTables
public import SPAnalysis.FeatureGramIntegral
import all SPAnalysis.FeatureGramIntegral
public import SPAnalysis.GramCellIntegral
import all SPAnalysis.GramCellIntegral
public import SPAnalysis.CellPowerTable
import all SPAnalysis.CellPowerTable
@[expose] public section


noncomputable section
open MeasureTheory Set SurveyPropagation.Fourier
namespace SPA.Global
open ThreeBox
set_option maxRecDepth 8000

structure TableFacts (n T d : ℕ) (v : ModeTables) : Prop where
  cutoff : 4*T^2+n^2≤4*(headSize*(n+2)+1)
  nodes : v.nodes.size=(if n=8 then 0 else mesh*T)+1
  coefficient : ∀ j<v.nodes.size, coefficientNode n j=some v.nodes[j]!
  regular : n≠8 → v.gram=modeGram n d ∧ v.averages=modeAverages n d (mesh*T) ∧
    v.weight=(modeWeights n (mesh*T)).map lowerPt ∧ (modeGram n d).all ok=true ∧ (modeWeights n (mesh*T)).all pos=true

theorem accepted_mode_table (n T d : ℕ) (v : ModeTables) (got : modeTables n T d=some v) : TableFacts n T d v := by
  let count := if n=8 then 0 else mesh*T
  by_cases cut : 4*T^2+n^2≤4*(headSize*(n+2)+1)
  · cases eqn : tabulateM (count+1) (coefficientNode n) with
    | none =>
      simp only [modeTables,show (if n=8 then 0 else mesh*T)=count by rfl,cut,guard_true,eqn] at got
      contradiction
    | some nodes =>
      obtain ⟨sz,ns⟩ := tabulate_success _ _ _ eqn
      have at_n (i : ℕ) (h : i<nodes.size) := ns i (sz ▸ h)
      by_cases high : n=8
      · have form : (⟨nodes,#[],#[],#[]⟩:ModeTables)=v := by
          simp only [modeTables,cut,guard_true,pure_bind,show (if n=8 then 0 else mesh*T)=count by rfl,
            eqn,if_pos high] at got
          exact Option.some.inj got
        subst v; exact ⟨cut,sz,at_n,fun no => (no high).elim⟩
      · let g := modeGram n d
        let a := modeAverages n d (mesh*T)
        let w := modeWeights n (mesh*T)
        have en : tabulateM (mesh*T+1) (coefficientNode n)=some nodes := by simpa [count,high] using eqn
        by_cases goodG : g.all ok=true
        · by_cases goodW : (a.all (·.all ok) && w.all pos)=true
          · have form : (⟨nodes,g,a,w.map lowerPt⟩:ModeTables)=v := by
              simp only [modeTables,cut,guard_true,high,if_false,en,pure_bind,
                ←show g=modeGram n d by rfl,←show a=modeAverages n d (mesh*T) by rfl,
                ←show w=modeWeights n (mesh*T) by rfl,goodG,goodW] at got
              exact Option.some.inj got
            subst v; refine ⟨cut,sz,at_n,fun _ => ⟨rfl,rfl,rfl,goodG,(Bool.and_eq_true_iff.mp goodW).2⟩⟩
          · simp only [modeTables,cut,guard_true,high,if_false,en,pure_bind,Option.bind_some,
              ←show g=modeGram n d by rfl,←show a=modeAverages n d (mesh*T) by rfl,
              ←show w=modeWeights n (mesh*T) by rfl,goodG,goodW] at got
            contradiction
        · simp only [modeTables,cut,guard_true,high,if_false,en,Option.bind_some,pure_bind,
            ←show g=modeGram n d by rfl,goodG] at got
          contradiction
  · simp [modeTables,cut] at got

private theorem fn_get [Inhabited α] (f : Fin N → α) (i : ℕ) (lt : i<N) :
    (Array.ofFn f)[i]! = f ⟨i,lt⟩ := by simp [getElem!_pos,Array.size_ofFn,lt]

private theorem map_get [Inhabited α] [Inhabited β] (f : α → β) (a : Array α) (i : ℕ) (lt : i<a.size) :
    (a.map f)[i]! = f a[i]! := by simp [getElem!_pos,Array.size_map,lt]

private theorem mapIdx_get [Inhabited α] [Inhabited β] (f : ℕ → α → β) (a : Array α) (i : ℕ) (lt : i<a.size) :
    (a.mapIdx f)[i]! = f i a[i]! := by simp [getElem!_pos,Array.size_mapIdx,lt]

theorem table_gram (n T d : ℕ) (v : ModeTables) (got : modeTables n T d=some v) (low : n≠8)
    (r s : Fin d) (sr : s.val≤r.val) :
    v.gram[triangle r.val s.val]!.Contains (∫ t in Ioi (0:ℝ),
      (coefficient (node n t) (r.val+1)).re*(coefficient (node n t) (s.val+1)).re*density n t) := by
  obtain ⟨eqn,_,_,check,_⟩ := (accepted_mode_table n T d v got).regular low
  have item : (modeGram n d)[triangle r.val s.val]! = _ := triangle_lookup
    (fun r s => gramEntry (features n d)[r]! (features n d)[s]! (evenMoments n d)) d r.val s.val r.isLt sr
  have idx : triangle r.val s.val < (modeGram n d).size := by rw [modeGram,size_triangle]; exact triangle_index r.isLt sr
  have g := Array.all_eq_true.mp check _ idx
  rw [←getElem!_pos (modeGram n d) (triangle r.val s.val) idx,item] at g
  rw [eqn,item]; exact checked_full_gram n d r s g

theorem table_average (n T d : ℕ) (v : ModeTables) (got : modeTables n T d=some v) (low : n≠8)
    (i : Fin d) (j : ℕ) (hj : j< mesh*T) :
    (v.averages[j]!)[i.val]!.Contains ((mesh:ℝ)*∫ t in ((j:ℝ)/mesh)..((j+1:ℕ)/(mesh:ℝ)),gramFeature n (i.val+1) t) := by
  obtain ⟨_,eqn,_,_,_⟩ := (accepted_mode_table n T d v got).regular low
  have u : ((rat (j+1) mesh)).Contains ((j+1:ℕ)/(mesh:ℝ)) := by simpa using I.contains_rat ((j:ℤ)+1) mesh (by decide)
  have l : (rat j mesh).Contains ((j:ℝ)/mesh) := by simpa using I.contains_rat (j:ℤ) mesh (by decide)
  have h := checked_cell_average n d i (show 0≤(j:ℝ)/mesh by positivity)
    (div_le_div_of_nonneg_right (show (j:ℝ)≤(j+1:ℕ) by exact_mod_cast Nat.le_succ j) (Nat.cast_nonneg mesh)) l u
  let integral := (features n d).map (fun row => row.mapIdx fun h v => overNat v (h+1))
  let row := (features n d)[i.val]!.mapIdx (fun h c => overNat c (h+1))
  have fi : i.val<(features n d).size := by simpa [features] using i.isLt
  have ir : i.val < integral.size := by simpa [integral] using fi
  have lookup (m : ℕ) : (primitiveRows integral m)[i.val]! = primitive row (rat m mesh) := by
    rw [primitiveRows,map_get _ integral i.val ir]
    dsimp only [integral,row]
    rw [map_get _ (features n d) i.val fi]
  rw [eqn,modeAverages,fn_get _ j hj,fn_get _ j (by omega),fn_get _ (j+1) (by omega)]
  change (averageRows (primitiveRows integral j) (primitiveRows integral (j+1)))[i.val]!.Contains _
  rw [averageRows,mapIdx_get _ (primitiveRows integral (j+1)) i.val (by simpa [primitiveRows] using ir),lookup,lookup]
  exact h

theorem table_weight (n T d : ℕ) (v : ModeTables) (got : modeTables n T d=some v) (low : n≠8)
    (j : ℕ) (hj : j< mesh*T) :
    ∃ z : ℝ,v.weight[j]!.Contains z ∧ 0<z ∧
      ∀ t ∈ Ioc ((j:ℝ)/mesh) ((j+1:ℕ)/(mesh:ℝ)),z≤gramWeight n t := by
  obtain ⟨_,_,eqn,_,check⟩ := (accepted_mode_table n T d v got).regular low
  let w := modeWeights n (mesh*T)
  have hj' : j<w.size := by simpa [w,modeWeights] using hj
  have pw : pos w[j]! = true := by rw [getElem!_pos w j hj']; exact Array.all_eq_true.mp check j hj'
  obtain ⟨good,p⟩ := Bool.and_eq_true_iff.mp pw
  have hpos : 0<w[j]!.lo := of_decide_eq_true p
  rw [eqn,map_get _ w j hj']
  refine ⟨w[j]!.lower,by simp [lowerPt,good,I.Contains,I.lower,I.upper],div_pos (by exact_mod_cast hpos) I.unit_pos,?_⟩
  intro t ht; exact (stored_weight_sound n _ j hj ht.1 ht.2 pw).2

end SPA.Global

