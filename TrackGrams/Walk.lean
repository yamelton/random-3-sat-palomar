module
public import TrackGrams.ModeInput
import all TrackGrams.ModeInput
@[expose] public section


namespace TrackGrams
open SPA SPA.Global SPA.Global.Reference SPA.ThreeBox
set_option maxHeartbeats 600000
set_option maxRecDepth 8192

def walk {α β : Type} [Inhabited α] (f : β → α → β) (v : Array α)
    (start : β) (b n : ℕ) :=
  (row (fun i => v[b+i]!) n).foldl f start

theorem walk_zero {α β : Type} [Inhabited α] (f : β → α → β) (v : Array α)
    (start : β) (b : ℕ) : walk f v start b 0=start := by
  simp [walk,row_zero]

theorem walk_succ {α β : Type} [Inhabited α] (f : β → α → β) (v : Array α)
    (start : β) (b n : ℕ) :
    walk f v start b (n+1)=f (walk f v start b n) v[b+n]! := by
  simp only [walk,row_succ,Array.foldl_push]

theorem walk_add {α β : Type} [Inhabited α] (f : β → α → β) (v : Array α)
    (start : β) (b m n : ℕ) :
    walk f v start b (m+n)=walk f v (walk f v start b m) (b+m) n := by
  induction n with
  | zero => simp [walk_zero]
  | succ n ih => rw [←add_assoc,walk_succ,walk_succ,ih,add_assoc]

theorem walk_all {α β : Type} [Inhabited α] (f : β → α → β) (v : Array α)
    (start : β) {n : ℕ} (h : v.size=n) :
    v.foldl f start = walk f v start 0 n := by
  have E : row (fun i => v[0+i]!) n = v := by
    refine arr_eq ((row_size _ _).trans h.symm) ?_
    intro i hi
    rw [row_get _ (hi.trans_eq (row_size _ _)),zero_add]
  rw [walk,E]

end TrackGrams
