module
public import SPAnalysis.OrbitLanes
import all SPAnalysis.OrbitLanes
public import GlobalAudit.OrbitReference
import all GlobalAudit.OrbitReference
public import Batteries.Tactic.OpenPrivate
@[expose] public section


namespace TrackGrams
open SPA SPA.Global SPA.Global.Reference SPA.Global.PackedMap SPA.ThreeBox
set_option maxHeartbeats 600000
set_option maxRecDepth 8192

private theorem sweepList {α : Type} (l : List ℕ) (start : α) (next : ℕ → α → α) :
    forIn (m:=Id) l start (fun i a => .yield (next i a)) =
      l.foldl (fun u i => next i u) start :=
  List.forIn_pure_yield_eq_foldl (m := Id) (l := l) next start

/- A range fold without early termination. -/
def sweep {α : Type} (n : ℕ) (start : α) (next : ℕ → α → α) : α :=
  forIn (m:=Id) [:n] start (fun i a => .yield (next i a))

theorem sweep_eq {α : Type} (n : ℕ) (start : α) (next : ℕ → α → α) :
    sweep n start next = (List.range' 0 n).foldl (fun u i => next i u) start := by
  simp only [sweep, Std.Legacy.Range.forIn_eq_forIn_range', sweepList]
  simp [Std.Legacy.Range.size]

theorem sweep_from {α : Type} (b n : ℕ) (start : α) (next : ℕ → α → α) :
    (forIn (m:=Id) [b:n+b] start (fun i a => .yield (next i a))) =
    sweep n start (fun i => next (i+b)) := by
  rw [sweep_eq, Std.Legacy.Range.forIn_eq_forIn_range', sweepList]
  have step (i : ℕ) : (List.range' (i+b) n).foldl (fun u j => next j u) start =
      (List.range' i n).foldl (fun u j => next (j+b) u) start := by
    induction n generalizing start i with
    | zero => rfl
    | succ n ih =>
      rw [List.range'_succ,List.range'_succ,List.foldl_cons,List.foldl_cons,
        show i+b+1=i+1+b by omega,ih]
  simpa [Std.Legacy.Range.size] using step 0

@[simp] theorem sweep_zero {α : Type} (start : α) (next : ℕ → α → α) :
    sweep 0 start next = start := by rw [sweep_eq]; rfl

theorem sweep_succ {α : Type} (n : ℕ) (start : α) (next : ℕ → α → α) :
    sweep (n+1) start next = next n (sweep n start next) := by
  simp [sweep_eq,List.range'_1_concat,List.foldl_append]

theorem sweeping {α : Type} (P : ℕ → α → Prop) (n : ℕ) (start : α) (next : ℕ → α → α)
    (base : P 0 start)
    (step : ∀ i < n, ∀ a, P i a → P (i+1) (next i a)) :
    P n (sweep n start next) := by
  induction n with
  | zero => simpa
  | succ n ih =>
    rw [sweep_succ]
    exact step n (by omega) _ (ih (fun i h => step i (by omega)))

/- A for loop whose guarded exits are all unreachable. -/
theorem continuing {α : Type} (P : ℕ → α → Prop) (n : ℕ) (start : α)
    (next : ℕ → α → Id (ForInStep α)) (base : P 0 start)
    (step : ∀ i < n, ∀ a, P i a → ∃ b, next i a = .yield b ∧ P (i+1) b) :
    P n (forIn (m:=Id) [:n] start next) := by
  rw [Std.Legacy.Range.forIn_eq_forIn_range']
  have aux (i k : ℕ) (a : α) (h : i+k=n) (p : P i a) :
      P n (forIn (m:=Id) (List.range' i k) a next) := by
    induction k generalizing i a with
    | zero => simpa [List.range'_zero,List.forIn_nil] using! (show P n a by rw [← h]; exact p)
    | succ k ih =>
      obtain ⟨b,hb,pb⟩ := step i (by omega) a p
      rw [List.range'_succ,List.forIn_cons,hb]
      exact ih (i+1) b (by omega) pb
  simpa [Std.Legacy.Range.size] using aux 0 n start (by omega) base

theorem get_push_lt {α : Type} [Inhabited α] {a : Array α} {i : ℕ} (x : α)
    (h : i < a.size) : (a.push x)[i]! = a[i]! := by
  rw [getElem!_pos _ i (by simp; omega),Array.getElem_push_lt h,getElem!_pos _ i h]

theorem get_push_eq {α : Type} [Inhabited α] (a : Array α) (x : α) :
    (a.push x)[a.size]! = x := by
  rw [getElem!_pos _ _ (by simp),Array.getElem_push_eq]

theorem get_rep {α : Type} [Inhabited α] (x : α) {i n : ℕ} (h : i < n) :
    (Array.replicate n x)[i]! = x := by
  rw [getElem!_pos _ _ (by simpa),Array.getElem_replicate]

theorem get_ofFn {α : Type} [Inhabited α] {n : ℕ} (f : Fin n → α) {i : ℕ} (h : i < n) :
    (Array.ofFn f)[i]! = f ⟨i,h⟩ := by
  rw [getElem!_pos _ _ (by simpa),Array.getElem_ofFn]

theorem get_modify {α : Type} [Inhabited α] {a : Array α} {i : ℕ} (j : ℕ) (f : α → α)
    (h : i < a.size) : (a.modify j f)[i]! = if j=i then f a[i]! else a[i]! := by
  rw [getElem!_pos _ _ (by simpa),Array.getElem_modify,getElem!_pos a i h]

theorem arr_eq {α : Type} [Inhabited α] {a b : Array α} (sz : a.size=b.size)
    (h : ∀ i < a.size, a[i]! = b[i]!) : a = b := by
  apply Array.ext sz
  intro i hi hj
  simpa only [getElem!_pos a i hi,getElem!_pos b i hj] using h i hi

end TrackGrams
