module
public import TrackGrams.GramProof
import all TrackGrams.GramProof
public import GlobalAudit
import all GlobalAudit
@[expose] public section


namespace TrackGrams
open SPA SPA.Global SPA.Global.Reference SPA.ThreeBox
set_option maxHeartbeats 900000
set_option maxRecDepth 8192
set_option backward.do.legacy true

theorem family_pass {k n : ℕ} {a : Array GramResult}
    (h : gramFamily k=some a) (s : a.size=n) :
    decide (certifiedBlocks k n=true)=true := by
  apply decide_eq_true
  simp [certifiedBlocks,h,s]

theorem family_five :
    gramFamily 5 = (do
      let t ← fourierTables 8 14
      let x ← (fiveTask 0).execute t
      let y ← (fiveTask 1).execute t
      return #[x,y]) := by
  rw [gramFamily]
  simp only [decide_true, Bool.or_true, guard, ite_true, pure_bind, if_neg (show (5:ℕ) ≠ 3 by decide),
    if_neg (show (5:ℕ) ≠ 4 by decide)]
  simp only [Option.bind_eq_bind]
  apply congrArg (Option.bind (fourierTables 8 14))
  funext t
  rfl

theorem pair_result {α β : Type} {a : α} {x y : β}
    (m : Option α) (f g : α → Option β) (e : m = some a)
    (hx : f a = some x) (hy : g a = some y) :
    (do let t ← m; let l ← f t; let r ← g t; pure #[l,r]) = some #[x,y] := by
  simp only [e, Option.bind_eq_bind, Option.bind_some, hx, hy]
  rfl

theorem finish_five {r : Run} {c : Catalog} {u : ℕ → RawEntry}
    (h : r.Finished c 2 u fiveTask)
    (ht : r.T=8) (hd : r.code=2) :
    decide (certifiedBlocks 5 2=true)=true := by
  have E : fourierTables 8 14=some (r.work c).tables := by
    have X := h.checked.work.tables
    have H : (r.work c).dim=14 := by change gramDim r.code=14; rw [hd]; rfl
    rwa [H,show (r.work c).T=8 from ht] at X
  obtain ⟨x,A⟩ := h.run 0 (by decide)
  obtain ⟨y,B⟩ := h.run 1 (by decide)
  refine family_pass (a:=#[x,y]) ?_ rfl
  exact family_five.trans (pair_result _ (fiveTask 0).execute (fiveTask 1).execute E A B)

def duration (k : ℕ) := if k=3 then 12 else 8
def maxActive (k : ℕ) := if k=3 then 15 else if k=4 then 17 else 14

def groupedTask (k : ℕ) (b : MomentBounds) : Task :=
  ⟨k,b,qBound k,rat 1 (if k=3 then 2 else if k=4 then 10 else 50),b.left,b.right⟩

def blockStep (k : ℕ) (ds : Array Domain) (t : Array ModeTables)
    (i : ℕ) (out : Array GramResult) : Option (ForInStep (Array GramResult)) := do
  let b ← boundsGroup ds (i*smallStride k) (smallStride k)
  let x ← (groupedTask k b).execute t
  return .yield (out.push x)

theorem family_small {k : ℕ} (h : k=3 ∨ k=4) :
    gramFamily k = (do
      let t ← fourierTables (duration k) (maxActive k)
      let ds ← panelFamily k
      let a ← forIn (m:=Option) [:ds.size/smallStride k] (#[] : Array GramResult) (blockStep k ds t)
      return a) := by
  have E : (k=3 || k=4 || k=5)=true := by rcases h with rfl|rfl <;> decide
  have K : k≠5 := by omega
  rw [gramFamily]
  simp only [E,guard,if_true,pure_bind,if_neg K,Option.bind_eq_bind,Option.bind_some]
  rfl

theorem finish_small {k n : ℕ} (h : k=3 ∨ k=4) {ds : Array Domain}
    (hd : panelFamily k=some ds) (hs : ds.size/smallStride k=n)
    {t : Array ModeTables} (ht : fourierTables (duration k) (maxActive k)=some t)
    (p : ∀ i<n, ∃ b, boundsGroup ds (i*smallStride k) (smallStride k)=some b ∧
        ∃ x, (groupedTask k b).execute t = some x) :
    decide (certifiedBlocks k n=true)=true := by
  let P (i : ℕ) (a : Array GramResult) := a.size=i
  have step (i : ℕ) (hi : i<n) (a : Array GramResult) (e : P i a) :
      ∃ y, blockStep k ds t i a=some (.yield y) ∧ P (i+1) y := by
    obtain ⟨b,B,x,X⟩ := p i hi
    refine ⟨a.push x,?_,?_⟩
    · simp only [blockStep,B,Option.bind_eq_bind,Option.bind_some,X]
      rfl
    · change a.size=i at e
      change (a.push x).size=i+1
      rw [Array.size_push,e]
  obtain ⟨a,A,S⟩ := accumulating P n #[] (blockStep k ds t) rfl step
  refine family_pass (a:=a) ?_ S
  rw [family_small h,ht]
  simp only [Option.bind_eq_bind,Option.bind_some,hd,hs,A]
  rfl

end TrackGrams
