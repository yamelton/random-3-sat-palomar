module
public import ThreeSat.Matching.Multiplicity
import all ThreeSat.Matching.Multiplicity
@[expose] public section


/-! Removing and replacing the label of one fixed vertex. -/

open Finset ThreeSat.Discrete Real
open scoped Classical
noncomputable section

namespace ThreeSat.Matching
variable {α ι κ : Type*}

theorem hist_succ [DecidableEq α] (a : α → ι) {x : α} {s : Finset α} (hx : x ∉ s) :
    hist a (insert x s) = hist a s + unitCount (a x) :=
  funext (hist_insert a hx)

theorem collect_add [Fintype ι] (f : ι → κ) (m k : ι → ℕ) :
    collect f (m + k) = collect f m + collect f k := by
  funext i
  simp only [collect,Pi.add_apply,Finset.sum_add_distrib]

theorem collect_unit [Fintype ι] (f : ι → κ) (i : ι) :
    collect f (unitCount i) = unitCount (f i) := by
  funext k
  simp [collect,unitCount]

theorem fact_succ [Fintype ι] (m : ι → ℕ) (i : ι) :
    fact (m + unitCount i) = fact m * (m i + 1) := by
  have H := ways_fact (show unitCount i ≤ m + unitCount i from le_add_self)
  rw [add_tsub_cancel_right,ways_unit,Pi.add_apply,unitCount,if_pos rfl] at H
  exact H.symm

def setAt (v : α) (i : ι) (x : α → ι) := Function.update x v i

variable [Nonempty ι] {a : α → κ} {f : ι → κ} {s : Finset α}
    {v : α} {i : ι} {m : ι → ℕ} {x : α → ι}

omit [Nonempty ι] in
theorem unchanged (i : ι) (hv : v ∉ s) (x : α → ι) (u : α) (hu : u ∈ s) :
    setAt v i x u = x u := by
  have hn : u ≠ v := fun h => hv (h ▸ hu)
  simp [setAt,hn]

theorem Placed.push (h : Placed a f s m x) (hv : v ∉ s) (hi : f i = a v) :
    Placed a f (insert v s) (m + unitCount i) (setAt v i x) := by
  refine ⟨?_,?_,?_⟩
  · intro y hy
    rcases mem_insert.mp hy with rfl|hy
    · simpa [setAt] using hi
    · rw [unchanged _ hv _ _ hy]
      exact h.allowed _ hy
  · rw [hist_succ _ hv,hist_congr (unchanged i hv x),h.count]
    simp [setAt]
  · intro y hy
    have hu : y ≠ v ∧ y ∉ s := by simpa [not_or] using hy
    simp [setAt,hu.1,h.outside y hu.2]

theorem Placed.pop (h : Placed a f (insert v s) (m + unitCount i) x) (hv : v ∉ s)
    (hi : x v = i) : Placed a f s m (setAt v (Classical.arbitrary ι) x) := by
  refine ⟨?_,?_,?_⟩
  · intro y hy
    rw [unchanged _ hv _ _ hy]
    exact h.allowed _ (mem_insert_of_mem hy)
  · rw [hist_congr (unchanged _ hv x)]
    have he := h.count
    rw [hist_succ _ hv,hi] at he
    exact add_right_cancel he
  · intro y hy
    by_cases he : y = v
    · subst y
      simp [setAt]
    · have hnot : y ∉ insert v s := by simpa [he] using hy
      simp [setAt,he,h.outside _ hnot]

variable [Fintype ι]

def fixedLabel (a : α → κ) (f : ι → κ) (s : Finset α) (m : ι → ℕ) (v : α) (i : ι) :=
  (labels a f (insert v s) (m + unitCount i)).filter (fun x => x v = i)

theorem fix_inv (hv : v ∉ s) (hi : f i = a v) :
    (fixedLabel a f s m v i).card = (labels a f s m).card ∧
    ∀ _h : (fixedLabel a f s m v i).Nonempty,
      (Law.draw (fixedLabel a f s m v i)).map (setAt v (Classical.arbitrary ι)) =
        Law.draw (labels a f s m) := by
  let d := Classical.arbitrary ι
  have hl (x) (hx : x ∈ fixedLabel a f s m v i) : setAt v d x ∈ labels a f s m :=
    mem_labels.mpr ((mem_labels.mp (mem_filter.mp hx).1).pop hv (mem_filter.mp hx).2)
  have hr (x) (hx : x ∈ labels a f s m) : setAt v i x ∈ fixedLabel a f s m v i :=
    mem_filter.mpr ⟨mem_labels.mpr ((mem_labels.mp hx).push hv hi),by simp [setAt]⟩
  have h₀ (x) (hx : x ∈ fixedLabel a f s m v i) : setAt v i (setAt v d x) = x := by
    have hx' : x v = i := (mem_filter.mp hx).2
    rw [setAt,setAt,Function.update_idem,← hx',Function.update_eq_self]
  have h₁ (x) (hx : x ∈ labels a f s m) : setAt v d (setAt v i x) = x := by
    have hx' : x v = d := (mem_labels.mp hx).outside _ hv
    rw [setAt,setAt,Function.update_idem,← hx',Function.update_eq_self]
  exact ⟨card_nbij' _ _ hl hr h₀ h₁,fun h => Law.draw_bij h _ _ hl hr h₀ h₁⟩

end ThreeSat.Matching
