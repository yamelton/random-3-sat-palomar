module
public import TrackGrams.LanePack
import all TrackGrams.LanePack
@[expose] public section

namespace TrackGrams.Lane
open TrackBatch Radix Finset
set_option maxHeartbeats 320000
set_option maxRecDepth 8192
set_option exponentiation.threshold 2048

def Columns (u : ℕ → Column) (e : Trial) :=
  Table.Valid Column (columnTest e.w.book.averages) 0 6144 u

theorem col_eq {u : ℕ → Column} {e : Trial} (h : Columns u e) {n q i : ℕ}
    (hn : n < 8) (hq : q < 12) (hi : i < 64) :
    u (index n q i) = encode count (fun c => (e.w.batch n c q).get i) := by
  let t := index n q i
  have ht : t = n*768 + (64*q+i) := rfl
  have h₁ : Nat.div t 768 = n := by change t/768=n;omega
  have h₂ : Nat.mod t 768 = 64*q+i := by change t%768=64*q+i;omega
  have h₃ : Nat.div (64*q+i) 64 = q := by change (64*q+i)/64=q;omega
  have h₄ : Nat.mod (64*q+i) 64 = i := by change (64*q+i)%64=i;omega
  have hp := h t (Nat.zero_le _) (by omega)
  simp only [columnTest,Bool.and_eq_true,Nat.beq_eq] at hp
  have he : u t = col e.w.book.averages t := by
    obtain ⟨⟨a,b⟩,c⟩ := hp
    generalize u t = j at a b c ⊢
    generalize col e.w.book.averages t = l at a b c ⊢
    cases j; cases l
    simp_all only [Column.mk.injEq,eq_comm]
  change u t = _
  rw [he,col]
  congr 1
  funext c
  simp only [vector,getAvg,h₁,h₂,h₃,h₄,Work.batch]

theorem inner_eq {u : ℕ → Column} {e : Trial} (h : Columns u e) {n q : ℕ}
    (hn : n < 8) (hq : q < 12) (r : ℕ) (f : ℕ → Score) (k : ℕ) (hk : k ≤ 64) :
    inner u n q (e.packs n q) (e.w.batch n r q) (pack count f) k =
      pack count (fun i => Score.block (e.packs n q) (e.w.batch n r q) (e.w.batch n i q) (f i) k) := by
  induction k with
  | zero => rfl
  | succ k ih =>
    let p := e.packs n q
    let a := e.w.batch n r q
    change blend count ((a.get k).scale (digit p k)) (u (index n q k))
      (inner u n q p a (pack count f) k) = _
    rw [col_eq h hn hq hk,ih (by omega),blend_eq _ (scaleBound a p k) (fun _ _ => baseBound _ k)]
    rfl

theorem sweep_eq {u : ℕ → Column} {e : Trial} (h : Columns u e) {n : ℕ}
    (hn : n < 8) (r m : ℕ) (hm : m ≤ 12) :
    sweep u e n r m = pack count (fun i => Score.sweep e n r i zero m) := by
  induction m with
  | zero => exact (pack_zero count).symm
  | succ m ih =>
    change block u e n r m (sweep u e n r m) = _
    rw [ih (by omega),block,inner_eq h hn hm r _ 64 le_rfl]
    rfl

theorem block_fits (p : ℕ) (a b : Averages) {z : Score} {n : ℕ}
    (h : Fits z n) (k : ℕ) : Fits (Score.block p a b z k) (n+k) := by
  induction k with
  | zero => exact h
  | succ k ih =>
    exact fits_add ih (productBound (scaleBound a p k) (baseBound b k))

theorem sweep_fits (e : Trial) (n r i m : ℕ) :
    Fits (Score.sweep e n r i zero m) (64*m) := by
  induction m with
  | zero => exact (by simp [Fits,zero] : Fits zero 0)
  | succ m ih =>
    rw [Nat.mul_succ]
    exact block_fits (e.packs n m) (e.w.batch n r m) (e.w.batch n i m) ih 64

def merge (x y : Score) : Score :=
  ⟨Nat.add x.ll y.ll,Nat.add x.lr y.lr,Nat.add x.hl y.hl,Nat.add x.hr y.hr⟩

theorem merge_zero (z : Score) : merge z zero = z := by simp [merge,zero]

theorem merge_add (x y : Score) (z : SignedBox) :
    merge x (y.add z) = (merge x y).add z := by
  unfold Score.add
  cases z.negative <;> simp [merge,Nat.add_assoc]

theorem merge_block (p : ℕ) (a b : Averages) (x y : Score) (k : ℕ) :
    merge x (Score.block p a b y k) = Score.block p a b (merge x y) k := by
  induction k with
  | zero => rfl
  | succ k ih =>
    change merge x (Score.cell p a b k (Score.block p a b y k)) =
      Score.cell p a b k (Score.block p a b (merge x y) k)
    rw [Score.cell,merge_add,ih]
    rfl

theorem merge_sweep (e : Trial) (n r i : ℕ) (x y : Score) (m : ℕ) :
    merge x (Score.sweep e n r i y m) = Score.sweep e n r i (merge x y) m := by
  induction m with
  | zero => rfl
  | succ m ih =>
    change merge x (Score.next e n r i m (Score.sweep e n r i y m)) =
      Score.next e n r i m (Score.sweep e n r i (merge x y) m)
    rw [Score.next,merge_block,ih]
    rfl

theorem merge_take {u : ℕ → Column} {e : Trial} (h : Columns u e) {n i : ℕ}
    (hn : n < 8) (hi : i < count) (r m : ℕ) (hm : m ≤ 12) (x : Score) :
    merge x (take (sweep u e n r m) i) = Score.sweep e n r i x m := by
  rw [sweep_eq h hn r m hm,take_pack (fun i _ => sweep_fits e n r i m) (by omega) hi,
    merge_sweep,merge_zero]

end TrackGrams.Lane
