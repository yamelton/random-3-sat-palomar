module
public import TrackGrams.Loop
import all TrackGrams.Loop
@[expose] public section


namespace TrackGrams
open SPA SPA.Global SPA.Global.Reference SPA.ThreeBox
set_option maxHeartbeats 600000
set_option maxRecDepth 8192

theorem accumulatingFrom {α : Type} (P : ℕ → α → Prop) (b n : ℕ) (start : α)
    (next : ℕ → α → Option (ForInStep α)) (base : P 0 start)
    (step : ∀ i < n, ∀ a, P i a → ∃ y, next (i+b) a = some (.yield y) ∧ P (i+1) y) :
    ∃ a, forIn (m:=Option) [b:n+b] start next = some a ∧ P n a := by
  rw [Std.Legacy.Range.forIn_eq_forIn_range']
  have aux (i k : ℕ) (a : α) (h : i+k=n) (p : P i a) :
      ∃ y, forIn (m:=Option) (List.range' (i+b) k) a next = some y ∧ P n y := by
    induction k generalizing i a with
    | zero =>
      rw [List.range'_zero,List.forIn_nil]
      exact ⟨a,rfl,by rw [← h]; exact p⟩
    | succ k ih =>
      obtain ⟨y,hb,pb⟩ := step i (by omega) a p
      rw [List.range'_succ,List.forIn_cons,hb,show i+b+1=i+1+b by omega]
      exact ih (i+1) y (by omega) pb
  simpa [Std.Legacy.Range.size] using aux 0 n start (by omega) base

theorem accumulating {α : Type} (P : ℕ → α → Prop) (n : ℕ) (start : α)
    (next : ℕ → α → Option (ForInStep α)) (base : P 0 start)
    (step : ∀ i < n, ∀ a, P i a → ∃ y, next i a = some (.yield y) ∧ P (i+1) y) :
    ∃ a, forIn (m:=Option) [:n] start next = some a ∧ P n a :=
  accumulatingFrom P 0 n start next base step

def row {α : Type} (f : ℕ → α) (n : ℕ) := Array.ofFn (fun i : Fin n => f i.val)

@[simp] theorem row_size {α : Type} (f : ℕ → α) (n : ℕ) : (row f n).size=n := Array.size_ofFn

theorem row_get {α : Type} [Inhabited α] (f : ℕ → α) {n i : ℕ} (h : i < n) :
    (row f n)[i]! = f i := get_ofFn _ h

theorem row_succ {α : Type} (f : ℕ → α) (n : ℕ) :
    row f (n+1) = (row f n).push (f n) := by
  unfold row
  rw [Array.ofFn_succ]
  rfl

theorem row_zero {α : Type} (f : ℕ → α) : row f 0 = #[] := Array.ofFn_zero

theorem tabulate_ok {α : Type} {n : ℕ} {f : ℕ → Option α} {g : ℕ → α}
    (h : ∀ i < n, f i = some (g i)) : tabulateM n f = some (row g n) := by
  let step (i : ℕ) (a : Array α) : Option (ForInStep (Array α)) := do
    let x ← f i
    return .yield (a.push x)
  let P (k : ℕ) (a : Array α) := a = row g k
  have B : P 0 (Array.mkEmpty n) := (row_zero g).symm
  have S (i : ℕ) (hi : i < n) (a : Array α) (p : P i a) :
      ∃ y, step i a = some (.yield y) ∧ P (i+1) y := by
    refine ⟨a.push (g i),by simp [step,h i hi],?_⟩
    change a = _ at p
    rw [p]
    exact (row_succ _ _).symm
  obtain ⟨a,A,T⟩ := accumulating P n (Array.mkEmpty n) step B S
  change (forIn (m:=Option) [:n] (Array.mkEmpty n) step >>= pure) = some (row g n)
  change a = _ at T
  rw [A,T]
  rfl

end TrackGrams
