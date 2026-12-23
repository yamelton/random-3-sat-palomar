module
public import TrackGrams.Score
import all TrackGrams.Score
@[expose] public section


namespace TrackGrams
open SPA SPA.Global SPA.Global.Reference SPA.ThreeBox
set_option maxHeartbeats 600000
set_option maxRecDepth 8192

theorem triangle_step (r : ℕ) : triangle (r+1) 0 = triangle r 0 + (r+1) := by
  unfold triangle
  rw [show (r+1)*(r+1+1)=r*(r+1)+2*(r+1) by ring]
  omega

theorem triangle_lt {r c d : ℕ} (hr : r<d) (hc : c≤r) :
    triangle r c < triangle d 0 := by
  induction d with
  | zero => omega
  | succ d ih =>
    rw [triangle_step]
    by_cases H : r=d
    · subst r; unfold triangle; omega
    have := ih (by omega)
    omega

theorem row_number {r c n : ℕ} (hr : r≤n) (hc : c≤r) :
    rowNumber (triangle r c) n = r := by
  induction n with
  | zero =>
    have E : r=0 := by omega
    rw [E]
    rfl
  | succ n ih =>
    change cond (Nat.ble (triangle (n+1) 0) (triangle r c))
      (n+1) (rowNumber (triangle r c) n) = r
    by_cases e : r=n+1
    · subst r
      rw [Nat.ble_eq.mpr (by unfold triangle; omega)]
      rfl
    have K := triangle_lt (show r<n+1 by omega) hc
    rw [show Nat.ble (triangle (n+1) 0) (triangle r c)=false
      from Bool.eq_false_iff.mpr (fun z => K.not_ge (Nat.ble_eq.mp z))]
    exact ih (by omega)

theorem row_append {α : Type} [Inhabited α] (f : ℕ → α) (m n : ℕ) :
    row f m ++ row (fun j => f (m+j)) n = row f (m+n) := by
  refine arr_eq (by simp) ?_
  intro i hi
  by_cases L : i< m
  · rw [get_append_left (by simpa),row_get _ L,row_get _ (show i< m+n by omega)]
  have H : i < m+n := by simpa using hi
  rw [get_append_right (by simpa using le_of_not_gt L) (by simpa using H),row_size,
    row_get _ (show i-m<n by omega),row_get _ H,show m+(i-m)=i by omega]

theorem triangle_eq {α : Type} [Inhabited α] {f : ℕ → ℕ → α} {g : ℕ → α} {d : ℕ}
    (h : ∀ r < d, ∀ c ≤ r, f r c=g (triangle r c)) :
    triangleTable f d=row g (triangle d 0) := by
  induction d with
  | zero => exact (row_zero _).symm
  | succ d ih =>
    rw [triangleTable,triangle_step,←row_append]
    rw [ih (fun r hr => h r (by omega))]
    suffices E : Array.ofFn (fun c : Fin (d+1) => f d c.val) =
        row (fun j => g (triangle d 0+j)) (d+1) by rw [E]
    refine arr_eq (by simp) ?_
    intro i hi
    have H := hi.trans_eq Array.size_ofFn
    rw [get_ofFn _ H,row_get _ H,show triangle d 0+i=triangle d i from rfl]
    exact h _ (by omega) _ (by omega)

end TrackGrams
