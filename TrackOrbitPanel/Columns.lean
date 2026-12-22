module
public import TrackOrbitPanel.Low
import all TrackOrbitPanel.Low
@[expose] public section


/-! Exact matrix columns, retaining the column bias, span and largest
coefficient radius. Prefix statistics and packing are checked separately. -/
namespace OrbitPanel
open SPA SPA.Global
open TrackPanels (tab tab_get tab_zero tab_succ)
open TrackGrams (ColState colInit colStep column packedCol digitAt pack_eq)
set_option maxHeartbeats 150000
set_option maxRecDepth 8192

structure Bounds where
  low : ℕ
  high : ℕ
  rad : ℕ
  deriving Inhabited, Repr

def statistics (f : Vec) (n : ℕ) : Bounds :=
  iter n ⟨0,0,0⟩ fun i s =>
    let g := (f i).grid
    let x := g.center
    ⟨high s.low x.debt,high s.high x.nat,high s.rad g.rad.nat⟩

def centers (f : Vec) (i : ℕ) := (f i).grid.center.val

def scan (f : Vec) (err : ℤ) (n : ℕ) : ColState :=
  let b := statistics f n
  ⟨none,tab (centers f) n,-(b.low:ℤ),max err (b.rad:ℤ),(b.high:ℤ)⟩

private theorem low_next (s : ℕ) (x : Z) :
    min (-(s:ℤ)) x.val = -(high s x.debt:ℤ) := by
  rw [high_eq,Z.debt_eq]
  omega

private theorem high_next (s : ℕ) (x : Z) :
    max (s:ℤ) x.val = (high s x.nat:ℤ) := by
  rw [high_eq,Z.nat_eq]
  omega

theorem column_eq {n : ℕ} {f : Vec} {g : ℕ → I} (e : ∀ i<n,(f i).asI=g i)
    (h : ∀ i<n,ok (g i)=true) {err : ℤ} (he : 0≤err) :
    column n g err = scan f err n := by
  have init : colInit n err=scan f err 0 := by
    simp [colInit,scan,statistics,iter_zero,tab_zero,Array.mkEmpty_eq,max_eq_left he]
  unfold column
  rw [init]
  refine advanceZero _ _ _ ?_
  intro i hi
  have q : toGrid (g i)=(f i).grid.asG := by rw [← e i hi,R.grid_eq]
  simp only [colStep,h i hi,Bool.not_true,Bool.false_eq_true,if_false,q,scan,statistics,iter_succ,
    tab_succ,← R.center_eq,← R.rad_eq,low_next,high_next,max_assoc]
  rfl

def encodeColumn (f : Vec) (bottom n : ℕ) :=
  iter n 0 fun i t =>
    let x := (f i).grid.center
    let digit := (x.addN bottom).nat
    Nat.add t (Nat.shiftLeft digit (Nat.mul 192 i))

theorem encodeColumn_eq (f : Vec) (bottom n : ℕ) :
    encodeColumn f bottom n =
      PackedMap.encode laneBase n (fun i => (centers f i - (-(bottom:ℤ))).toNat) := by
  induction n with
  | zero => rfl
  | succ n ih =>
    rw [PackedMap.encode_split]
    change encodeColumn f bottom n +
      ((((f n).grid.center.addN bottom).nat) <<< (192*n))=_
    rw [ih,Nat.shiftLeft_eq,pow_mul,Z.nat_eq,Z.val_addN]
    simp only [PackedMap.encode,Nat.mul_zero,Nat.add_zero,sub_neg_eq_add,centers]
    rw [mul_comm _ ((2^192)^n)]
    rfl

theorem packed_eq (f : Vec) (bottom n : ℕ) :
    packedCol n (tab (centers f) n) (-(bottom:ℤ)) = encodeColumn f bottom n := by
  rw [packedCol,pack_eq,encodeColumn_eq]
  suffices H : ∀ (u v : ℕ → ℕ) (n : ℕ), (∀ i<n,u i=v i) →
      PackedMap.encode laneBase n u=PackedMap.encode laneBase n v by
    refine H _ _ _ ?_
    intro i hi
    rw [digitAt,Nat.zero_add,tab_get _ hi]
  intro u v k e
  induction k generalizing u v with
  | zero => rfl
  | succ k ih =>
    rw [PackedMap.encode,PackedMap.encode,e 0 (by omega)]
    rw [ih _ _ (fun i hi => e (i+1) (by omega))]

structure Column where
  packed : ℕ
  shift : ℕ
  span : ℕ
  err : ℕ
  deriving Inhabited, Repr

def Column.test (f : Vec) (n : ℕ) (c : Column) :=
  let b := statistics f n
  Nat.beq b.low c.shift && Nat.beq (Nat.add b.high b.low) c.span &&
    Nat.beq b.rad c.err && Nat.beq (encodeColumn f c.shift n) c.packed

def Column.compute (f : Vec) (n : ℕ) : Column :=
  let b := statistics f n
  ⟨encodeColumn f b.low n,b.low,Nat.add b.high b.low,b.rad⟩

theorem Column.checked {f : Vec} {n : ℕ} {c : Column} (h : c.test f n=true) :
    (statistics f n).low=c.shift ∧
    ((↑(statistics f n).high:ℤ) - (-(↑(statistics f n).low:ℤ))).toNat=c.span ∧
    (statistics f n).rad=c.err ∧
    packedCol n (tab (centers f) n) (-(↑(statistics f n).low:ℤ))=c.packed := by
  simp only [test,Bool.and_eq_true,Nat.beq_eq] at h
  obtain ⟨⟨⟨l,s⟩,e⟩,p⟩ := h
  refine ⟨l,?_,e,?_⟩
  · rw [← s]
    change _ = (statistics f n).high+(statistics f n).low
    omega
  · rw [l,packed_eq,p]

end OrbitPanel

