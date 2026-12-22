module
public import SPAnalysis.PhysicalModes
import all SPAnalysis.PhysicalModes
public import SPAnalysis.ActiveBlock
import all SPAnalysis.ActiveBlock
@[expose] public section


noncomputable section
namespace SPA.Global
open ThreeBox
set_option maxRecDepth 8000

def momentScale (k : ℕ) (weightRate : I) := overNat (scale weightRate (k*(k-1))) 2
def nodeSums (tables : Array ModeTables) (caps : SpectralInput) :=
  tables.map (fun t => t.nodes.map (nodeUpper caps))
def pivotFloor (k : ℕ) := rat (if k=3 then 44 else if k=4 then 35 else 23) 1000

private theorem accepted_bind {x : Option α} {f : α → Option β} {z : β}
    (h : (x >>= f)=some z) : ∃ y,x=some y ∧ f y=some z := by
  cases x with
  | none => contradiction
  | some y => exact ⟨y,rfl,h⟩

structure GramTrace (k : ℕ) (b : MomentBounds) (tables : Array ModeTables)
    (sigma tau dampRate weightRate : I) (result : GramResult) where
  caps : SpectralInput
  active : Box
  zeroBounds : Box
  modes : Array ModeTerm
  input : spectralInput k b=some caps
  block : positiveBlock k b (momentScale k weightRate) tau=some active
  parameters : pos tau=true ∧ below tau sigma=true ∧ pos (scale dampRate k)=true ∧ tables.size=9
  zeroTable : tabulateM tables.size (fun n => dampingAtZero sigma tau (scale dampRate k)
    (nodeSums tables caps)[n]!)=some zeroBounds
  modeTable : tabulateM 8 (fun n => modeTerm sigma tau (scale dampRate k) zeroBounds[n]!
    zeroBounds[8]! caps.meshError tables[n]! (nodeSums tables caps)[n]!)=some modes
  dimension : result.dim=active.size
  pivot : leastPivot active.size (checkedMatrix sigma tau zeroBounds[8]! active modes) (pivotFloor k)=some result.least

theorem accepted_gram_test {k : ℕ} {b : MomentBounds} {tables : Array ModeTables}
    {sigma tau dampRate weightRate : I} {result : GramResult}
    (got : gramTest k b tables sigma tau dampRate weightRate=some result) :
    Nonempty (GramTrace k b tables sigma tau dampRate weightRate result) := by
  unfold gramTest at got
  obtain ⟨caps,cs,next⟩ := accepted_bind got
  obtain ⟨ds,dsok,next⟩ := accepted_bind next
  let good := pos tau && below tau sigma && pos (scale dampRate k) && decide (tables.size=9)
  change (do
    guard (good=true)
    let zs ← tabulateM tables.size (fun n => dampingAtZero sigma tau (scale dampRate k) (nodeSums tables caps)[n]!)
    let ms ← tabulateM 8 (fun n => modeTerm sigma tau (scale dampRate k) zs[n]! zs[8]!
      caps.meshError tables[n]! (nodeSums tables caps)[n]!)
    let p ← leastPivot ds.size (checkedMatrix sigma tau zs[8]! ds ms) (pivotFloor k)
    pure (⟨k,b.first,b.last,dampRate,weightRate,ds.size,p⟩:GramResult))=some result at next
  by_cases hg : good=true
  · simp only [hg,guard_true,pure_bind] at next
    obtain ⟨zs,zok,next⟩ := accepted_bind next
    obtain ⟨ms,mok,next⟩ := accepted_bind next
    obtain ⟨p,pok,last⟩ := accepted_bind next
    have e : (⟨k,b.first,b.last,dampRate,weightRate,ds.size,p⟩:GramResult)=result := Option.some.inj last
    subst result
    exact ⟨⟨caps,ds,zs,ms,cs,dsok,by simpa [good,Bool.and_eq_true,and_assoc] using hg,zok,mok,rfl,pok⟩⟩
  · simp [hg] at next

theorem damping_zero_data {sigma tau rate : I} {values : Box} {out : I}
    (got : dampingAtZero sigma tau rate values=some out) :
    let f := transformedDamping sigma tau rate values[0]!
    out=upperPt f ∧ ok f=true ∧ out.Contains f.upper ∧ out.Contains out.upper ∧ out.upper=f.upper := by
  let f := transformedDamping sigma tau rate values[0]!
  by_cases good : ok f=true
  · change (do guard (ok f=true); pure (upperPt f))=some out at got
    simp only [good,guard_true,pure_bind] at got
    have e : upperPt f=out := Option.some.inj got
    subst out; refine ⟨rfl,good,?_,?_,?_⟩ <;> simp [upperPt,good,I.Contains,I.lower,I.upper,f] at *
  · change (do guard (ok f=true); pure (upperPt f))=some out at got
    simp [good] at got

theorem active_points {k : ℕ} {b : MomentBounds} {A tau : I} {ds : Box}
    (got : positiveBlock k b A tau=some ds) : ∀ i<ds.size,ds[i]!.Contains ds[i]!.upper ∧ 0<ds[i]!.lo := by
  obtain ⟨_,facts,_,_⟩ := positive_block_facts k b A tau ds got
  intro i hi; obtain ⟨kept,p⟩ := facts.kept i hi
  have good := facts.valid i (hi.trans_le facts.size)
  rw [kept]; simp [upperPt,good,I.Contains,I.upper,I.lower,p]

theorem physical_matrix_positive {k T d : ℕ} {b : MomentBounds} {tables : Array ModeTables}
    {sigma tau dampRate weightRate : I} {result : GramResult}
    (built : fourierTables T d=some tables) (trace : GramTrace k b tables sigma tau dampRate weightRate result)
    (size : result.dim≤d) {σ τ : ℝ} (hs : sigma.Contains σ) (ht : tau.Contains τ)
    (v : Fin trace.active.size → ℝ) (nz : v≠0) :
    let zs := trace.zeroBounds
    let ms := trace.modes
    let values := fun n => physicalValues n zs[n]!.upper zs[8]!.upper
    (0:ℝ)<blockForm (fun r c : Fin trace.active.size =>
      realEntry ms values σ τ zs[8]!.upper (fun i => trace.active[i]!.upper)
        (max r.val c.val) (min r.val c.val)) v := by
  obtain ⟨_,len,table⟩ := fourier_tables_facts T d tables built
  obtain ⟨_,zeroAt⟩ := tabulate_success _ _ _ trace.zeroTable
  have bound (n : ℕ) (hn : n<9) := (damping_zero_data (zeroAt n (len ▸ hn))).2.2.2.1
  obtain ⟨mLen,atMode⟩ := tabulate_success _ _ _ trace.modeTable
  have floor : 0≤(pivotFloor k).hi := by
    by_cases h : k=3
    · simpa only [pivotFloor,if_pos h] using (by decide : 0≤(rat 44 1000).hi)
    · by_cases h' : k=4
      · simpa only [pivotFloor,if_neg h,if_pos h'] using (by decide : 0≤(rat 35 1000).hi)
      · simpa only [pivotFloor,if_neg h,if_neg h'] using (by decide : 0≤(rat 23 1000).hi)
  refine checked_matrix_positive hs ht (bound 8 (by decide)) _ _ (active_points trace.block) _
    (fun n => physicalValues n trace.zeroBounds[n]!.upper trace.zeroBounds[8]!.upper) ?_ floor trace.pivot v nz
  intro n hn
  have n8 : n<8 := mLen ▸ hn
  exact physical_mode_entries (table n (by omega)) (by omega) (trace.dimension ▸ size) (atMode n n8)
    (bound n (by omega)) (bound 8 (by decide))

end SPA.Global
