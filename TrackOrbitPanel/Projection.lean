module
public import TrackOrbitPanel.Vector
import all TrackOrbitPanel.Vector
public import TrackOrbitPanel.Range
import all TrackOrbitPanel.Range
@[expose] public section


/-! Indexed packed projections. The arithmetic keeps the two signed sums
separate. The test for absence of carry is exactly the original test. -/
namespace OrbitPanel
open SPA SPA.Global
open TrackPanels (tab tab_get)
set_option maxHeartbeats 300000
set_option maxRecDepth 8192

structure PM where
  p : ℕ → ℕ
  s : ℕ → Z
  width : ℕ
  err : Z
  deriving Inhabited

def PM.read (m : PM) (rows cols : ℕ) : PackedMap :=
  ⟨rows,tab m.p cols,tab (fun j => (m.s j).val) cols,m.width,m.err.val⟩

structure Sums where
  p : ℕ
  n : ℕ
  bias : Z
  total : ℕ
  biggest : ℕ
  deriving Inhabited, Repr

def Sums.read (t : Sums) : PackedSums := ⟨t.p,t.n,t.bias.val,t.total,t.biggest⟩

def PM.accum (m : PM) (x : ℕ → Z) (n : ℕ) : Sums :=
  iter n ⟨0,0,Z.pos 0,0,0⟩ fun i t =>
    let v := x i
    ⟨Nat.add t.p (Nat.mul (m.p i) v.nat),Nat.add t.n (Nat.mul (m.p i) v.debt),
      t.bias.add (v.mul (m.s i)),Nat.add t.total v.mag,high t.biggest v.mag⟩

private theorem inc_p (a b : ℕ) (z : ℤ) :
    (if z>0 then a+b*z.natAbs else a) = a+b*z.toNat := by
  by_cases h : z>0
  · rw [if_pos h,show z.natAbs=z.toNat by omega]
  · simp [h,show z.toNat=0 by omega]

private theorem inc_n (a b : ℕ) (z : ℤ) :
    (if z<0 then a+b*z.natAbs else a) = a+b*(-z).toNat := by
  by_cases h : z<0
  · rw [if_pos h,show z.natAbs=(-z).toNat by omega]
  · simp [h,show (-z).toNat=0 by omega]

theorem PM.accum_eq (m : PM) (x : ℕ → Z) {rows cols n : ℕ} (h : n≤cols) :
    packedSums (m.read rows cols) (tab (fun i => (x i).val) cols) n = (m.accum x n).read := by
  induction n with
  | zero => rfl
  | succ n ih =>
    have lt : n<cols := h
    rw [packedSums,ih lt.le]
    simp only [PM.read,tab_get _ lt,Sums.read,inc_p,inc_n,accum,iter_succ,Z.val_add,
      Z.val_mul,Z.mag_eq,Z.nat_eq,Z.debt_eq,high_eq]
    rfl

structure Projection where
  pass : Bool
  point : ℕ → R

def PM.project (m : PM) (x : ℕ → Z) (cols : ℕ) : Projection :=
  let t := m.accum x cols
  let e := m.err.times t.total
  ⟨Nat.ble (Nat.mul t.biggest m.width) (mask 192),fun i =>
    let v := (⟨lane 192 t.p i,lane 192 t.n i⟩ : Z).add t.bias
    ⟨(v.sub e).floor 60,(v.add e).ceil 60⟩⟩

theorem PM.project_eq (m : PM) (x : ℕ → Z) (rows cols : ℕ)
    (h : (m.project x cols).pass=true) :
    mapPoints (m.read rows cols) (tab (fun i => (x i).val) cols) =
      some (tab (fun i => ((m.project x cols).point i).asG) rows) := by
  have good : ¬ (m.accum x cols).biggest*m.width ≥ laneBase := by
    change Nat.ble ((m.accum x cols).biggest*m.width) (2^192-1) = true at h
    rw [Nat.ble_eq] at h
    change ¬ _ ≥ 2^192
    omega
  unfold mapPoints
  simp only [tab_size,m.accum_eq x le_rfl]
  simp [PM.read,Sums.read,good,PackedMap.decoder_eq]
  unfold tab
  apply Array.ext
  · simp
  · intro i _ _
    simp [project,R.asG,lane_eq,readLane,laneBase,laneBits,gridBits]

end OrbitPanel
