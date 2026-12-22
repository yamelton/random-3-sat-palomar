module
public import SPAnalysis.PivotForm
import all SPAnalysis.PivotForm
public import GlobalAudit.Spectral
import all GlobalAudit.Spectral
@[expose] public section


noncomputable section
namespace SPA.Global

private theorem box_entry {n : ℕ} (f : Fin n → Fin n → I) (i j : Fin n) :
    entry (Vector.ofFn fun a => Vector.ofFn (f a)) i j = f i j := by
  simp [entry,Vector.get]
  congr 1 <;> apply Fin.ext <;> rfl

private theorem next_encloses {n : ℕ} {a : SquareBox (n+1)}
    {A : Fin (n+1) → Fin (n+1) → ℝ}
    (ha : ∀ i j, (entry a i j).Contains (A i j)) (hp : 0 < (entry a 0 0).lo)
    (i j : Fin n) :
    (entry (schurBox a (recipPos (entry a 0 0))) i j).Contains (nextBlock A i j) := by
  rw [schurBox,box_entry]
  exact I.contains_sub (ha _ _) (I.contains_mul (I.contains_mul (ha _ _) (I.contains_recipPos (ha 0 0) hp)) (ha _ _))

/-- A successful test with a nonnegative pivot floor proves strict positive
definiteness of every real symmetric matrix enclosed entry by entry. -/
theorem pivotLoop_sound {floor : I} (f0 : 0 ≤ floor.hi) (n : ℕ) (a : SquareBox n)
    (A : Fin n → Fin n → ℝ) (sym : ∀ i j, A i j = A j i)
    (enc : ∀ i j, (entry a i j).Contains (A i j)) {result : I}
    (ok : pivotLoop floor n a = some result) (v : Fin n → ℝ) (nonzero : v ≠ 0) :
    0 < blockForm A v := by
  induction n generalizing result with
  | zero => exact False.elim (nonzero (funext fun i => Fin.elim0 i))
  | succ n ih =>
    let p := entry a 0 0
    have good : below floor p = true := by
      by_contra bad; simp [pivotLoop,show below floor (entry a 0 0)=false from Bool.eq_false_iff.mpr bad] at ok
    have gt : floor.hi < p.lo := by
      have g := good; simp only [below,Bool.and_eq_true,decide_eq_true_eq] at g; exact g.2
    have pos := f0.trans_lt gt
    have realPos : 0 < A 0 0 := (div_pos (by exact_mod_cast pos : (0:ℝ)<p.lo) I.unit_pos).trans_le (enc 0 0).1
    let next := schurBox a (recipPos p)
    have tail : ∃ x, pivotLoop floor n next = some x := by
      cases h : pivotLoop floor n next with
      | some q => exact ⟨q,rfl⟩
      | none =>
        have hg : below floor (entry a 0 0)=true := good
        dsimp only [next,p] at h
        simp [pivotLoop,hg,h] at ok
    obtain ⟨q,hq⟩ := tail
    have sy (i j : Fin n) : nextBlock A i j=nextBlock A j i := by
      change A i.succ j.succ - _ = A j.succ i.succ - _
      rw [sym i.succ j.succ]; ring
    exact positive_of_positive_schur A sym realPos (ih next (nextBlock A) sy (next_encloses enc pos) hq) v nonzero

theorem leastPivot_sound {floor result : I} (f0 : 0 ≤ floor.hi) (n : ℕ) (m : ThreeBox.Box)
    (A : Fin n → Fin n → ℝ) (sym : ∀ i j, A i j=A j i)
    (enc : ∀ (i j : Fin n), j ≤ i → (m[triangle i.val j.val]!).Contains (A i j))
    (checked : leastPivot n m floor = some result) (v : Fin n → ℝ) (nonzero : v ≠ 0) :
    0 < blockForm A v := by
  apply pivotLoop_sound f0 n (fromTriangle n m) A sym _ checked v nonzero
  intro i j; rw [fromTriangle,box_entry]
  rcases le_total j i with h|h
  · have h' : j.val ≤ i.val := h
    simpa only [max_eq_left h',min_eq_right h'] using enc i j h
  · have h' : i.val ≤ j.val := h
    rw [sym i j]; simpa only [max_eq_right h',min_eq_left h'] using enc j i h

end SPA.Global
