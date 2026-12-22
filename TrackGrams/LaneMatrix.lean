module
public import TrackGrams.LaneSweep
import all TrackGrams.LaneSweep
public import TrackGrams.Triangle
import all TrackGrams.Triangle
@[expose] public section

namespace TrackGrams.Lane
open TrackBatch Radix Finset
set_option maxHeartbeats 320000
set_option maxRecDepth 8192
set_option exponentiation.threshold 2048

open SPA SPA.Global

def rowIndex (p n r : ℕ) := Nat.add (Nat.mul p 136) (Nat.add (Nat.mul n 17) r)

def advance (e : Trial) (v : ℕ → Score) (p r c n : ℕ) (s : MatrixStep) : MatrixStep :=
  let w := sub s.score.value (e.correction r c n)
  ⟨s.good && ok w, merge (Score.ofI w) (take (v (rowIndex p n r)) c)⟩

def compute (e : Trial) (v : ℕ → Score) (p r c m : ℕ) :=
  Nat.rec (motive:=fun _ => MatrixStep) (matrixFirst e r c) (advance e v p r c) m

def entry (e : Trial) (v : ℕ → Score) (p r c : ℕ) (a : RawEntry) :=
  let t := compute e v p r c 8
  let y := t.score.value
  t.good && decide (y.lo=a.value.lo ∧ y.hi=a.value.hi)

def test (e : ℕ → Trial) (v : ℕ → Score) (i : ℕ) (a : RawEntry) :=
  let p := Nat.div i 153
  let t := Nat.mod i 153
  let r := rowNumber t 16
  cond (Nat.ble (e p).frame.dim r) true (entry (e p) v p r (Nat.sub t (triangle r 0)) a)

def Correct (e : ℕ → Trial) (u : ℕ → Column) (v : ℕ → Score) (N : ℕ) :=
  Table.Valid Score (resultTest e u) 0 (136*N) v

theorem matches_eq (x y : Score) (h : matchesScore x y = true) : x = y := by
  cases x; cases y
  simpa only [matchesScore,Nat.beq_eq,Bool.and_eq_true,Score.mk.injEq,and_assoc] using h

theorem result_eq {e : ℕ → Trial} {u : ℕ → Column} {v : ℕ → Score} {N : ℕ}
    (h : Correct e u v N) {p n r : ℕ} (hp : p < N) (hn : n < 8) (hr : r < 17) :
    v (rowIndex p n r) = sweep u (e p) n r (e p).w.T := by
  let j := rowIndex p n r
  have hj : j = p*136+(n*17+r) := rfl
  have h₁ : Nat.div j 136 = p := by change j/136=p;omega
  have h₂ : Nat.mod (Nat.div j 17) 8 = n := by change j/17%8=n;omega
  have h₃ : Nat.mod j 17 = r := by change j%17=r;omega
  have he := (matches_eq _ _ (h j (by omega) (by omega))).symm
  simp only [result,h₁,h₂,h₃] at he
  exact he

theorem compute_eq {e : ℕ → Trial} {u : ℕ → Column} {v : ℕ → Score} {N : ℕ}
    (h : Correct e u v N) {p r c : ℕ} (hp : p < N)
    (hu : Columns u (e p)) (ht : (e p).w.T ≤ 12)
    (hr : r < 17) (hc : c < 17) (m : ℕ) (hm : m ≤ 8) :
    compute (e p) v p r c m = matrixAt (e p) r c m := by
  induction m with
  | zero => rfl
  | succ m ih =>
    change advance (e p) v p r c m (compute (e p) v p r c m) =
      matrixNext (e p) r c m (matrixAt (e p) r c m)
    rw [ih (by omega),advance,result_eq h hp hm hr]
    simp only [merge_take hu hm hc r _ ht]
    rfl

theorem rowNumber_bounds (k t : ℕ) (ht : t < triangle (k+1) 0) :
    rowNumber t k ≤ k ∧ t - triangle (rowNumber t k) 0 ≤ rowNumber t k := by
  induction k with
  | zero =>
    change t < 1 at ht
    obtain rfl : t = 0 := by omega
    decide
  | succ k ih =>
    change (cond (Nat.ble (triangle (k+1) 0) t) (k+1) (rowNumber t k)) ≤ k+1 ∧
      t - triangle (cond (Nat.ble (triangle (k+1) 0) t) (k+1) (rowNumber t k)) 0 ≤
        (cond (Nat.ble (triangle (k+1) 0) t) (k+1) (rowNumber t k))
    cases h : Nat.ble (triangle (k+1) 0) t with
    | true =>
      simp only [cond_true]
      rw [triangle_step] at ht
      omega
    | false =>
      have h' : ¬ triangle (k+1) 0 ≤ t := by rw [← Nat.ble_eq,h]; decide
      have hh := ih (by omega)
      exact ⟨hh.1.trans (Nat.le_succ _),hh.2⟩

theorem transfer (cfg : Run) (book : Catalog) (u : ℕ → Column) (v : ℕ → Score) (N : ℕ)
    (hc : Table.Valid Column (columnTest book.averages) 0 6144 u)
    (ht : cfg.T ≤ 12)
    (h : Correct (cfg.trial book) u v N)
    (a b : ℕ) (hb : b ≤ 153*N) (z : ℕ → RawEntry)
    (hz : Table.Valid RawEntry (test (cfg.trial book) v) a b z) :
    Table.Valid RawEntry (matrixTest (cfg.trial book)) a b z := by
  intro i hi hj
  let p := Nat.div i 153
  let t := Nat.mod i 153
  let r := rowNumber t 16
  let c := Nat.sub t (triangle r 0)
  have hp : p < N := by change i/153 < N;omega
  have hh := rowNumber_bounds 16 t (show i%153 < 153 by omega)
  have hr : r < 17 := Nat.lt_succ_of_le hh.1
  have hq : c < 17 := lt_of_le_of_lt hh.2 hr
  have he := compute_eq h hp hc ht hr hq 8 le_rfl
  dsimp only [p,r,c,t] at he
  have hf := hz i hi hj
  simp only [test,entry,he] at hf
  exact hf

#print axioms transfer
end TrackGrams.Lane
