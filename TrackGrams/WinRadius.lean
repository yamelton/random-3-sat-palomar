module
public import TrackReference.Pivot
import all TrackReference.Pivot
public import TrackBatch.Gram
import all TrackBatch.Gram
@[expose] public section


/-! Exact column maxima, retained radii and per-column checks for every window. -/
namespace TrackHigh
open ThreeSat Packet Radar Cascade TrackBatch TrackPower
open TrackPower.Window (GridOK Mat)
set_option maxHeartbeats 240000
set_option maxRecDepth 8192
set_option exponentiation.threshold 2048

theorem left_size : left.size = 166 := by decide +kernel
theorem right_size : right.size = 91 := by decide +kernel

def peak (d : Mat) (j : ℕ) : ℕ → ℕ :=
  Nat.rec 0 fun i r => max r (d i j)

theorem peak_eq {G : Limit.Grid} {x v d : Mat} (hg : GridOK G x v d)
    {j : ℕ} (hj : j < 91) (n : ℕ) (hn : n ≤ 166) :
    (peak d j n : ℤ) = maximum n (fun i => (Limit.getAt G i j).d) := by
  induction n with
  | zero => unfold maximum; rw [show Array.range 0 = #[] from Array.eq_empty_of_size_eq_zero (by simp)]; rfl
  | succ n ih =>
    rw [maximum,Array.range_succ,Array.foldl_append]
    change (↑(max (peak d j n) (d n j)) : ℤ) =
      max (maximum n (fun i => (Limit.getAt G i j).d)) (Limit.getAt G n j).d
    rw [Nat.cast_max,ih (by omega),hg n hn j hj]

theorem le_peak (d : Mat) (j n i : ℕ) (hi : i < n) :
    d i j ≤ peak d j n := by
  induction n with
  | zero => omega
  | succ n ih =>
    change d i j ≤ max (peak d j n) (d n j)
    obtain h|rfl := Nat.lt_or_eq_of_le (Nat.le_of_lt_succ hi)
    · exact le_max_of_le_left (ih h)
    · exact le_max_right _ _

def cost (p : ℕ) := Nat.mul (Nat.mul 12800353 1026) (Nat.mul p p)
def price (b : Band) := (1000*(Limit.scale-b.res)).toNat
def root (b : Band) (p : ℕ) :=
  TrackReference.Windows.hi (Nat.succ (Nat.div (cost p) (price b)))

def RadTest (b : Band) (d : Mat) (r : ℕ → ℕ) (j : ℕ) :=
  let p := peak d j 166
  let z := r j
  bif Nat.ble j 4 then Nat.beq z (2^46) else
    Nat.beq z (root b p) && Nat.ble 1 z && Nat.ble (cost p) (Nat.mul (price b) (Nat.mul z z))

theorem cost_eq (p : ℕ) : (cost p : ℤ) = bar * amp * (p : ℤ)^2 := by
  change (↑(12800353*1026*(p*p):ℕ) : ℤ) = _
  rw [Int.natCast_mul,Int.natCast_mul,Int.natCast_mul,pow_two]
  rfl

theorem root_eq (b : Band) (hb : b.res ≤ Limit.scale) (p : ℕ) :
    (root b p : ℤ) = Prior.highRoot (bar*amp*(p : ℤ)^2 / (1000*(Limit.scale-b.res))+1) := by
  have hh : 0 ≤ 1000*(Limit.scale-b.res) := by omega
  rw [root,TrackReference.Windows.highRoot_eq]
  change Prior.highRoot (↑(cost p / price b + 1 : ℕ)) = _
  rw [Int.natCast_succ,Int.natCast_ediv,cost_eq,price,Int.toNat_of_nonneg hh]

structure RadiiOK (G : Limit.Grid) (b : Band) (r : ℕ → ℕ) : Prop where
  rad_eq (j : ℕ) (hj : j < 91) : Linear.val (radii left right G b) j = (r j : ℤ)
  scales : Cascade.scales left right G b (radii left right G b) = true

theorem rangeAll_eq (n : ℕ) (f : ℕ → Bool) : rangeAll n f = true ↔ ∀ i < n, f i = true := by
  simp [rangeAll,List.all_eq_true]

theorem radii_ok {G : Limit.Grid} {x v d : Mat} (hg : GridOK G x v d)
    {b : Band} (hb : b.res ≤ Limit.scale) {r : ℕ → ℕ}
    (ht : Gram.allBelow (RadTest b d r) 91 = true) :
    RadiiOK G b r := by
  have test := Gram.allBelow_true.mp ht
  have val (j : ℕ) (hj : j < 91) : Linear.val (radii left right G b) j = (r j : ℤ) := by
    rw [radii,right_size,Linear.val_tab _ hj,left_size]
    have h := test j hj
    unfold RadTest at h
    by_cases h0 : j < first
    · have hble : Nat.ble j 4 = true := Nat.ble_eq.mpr (by unfold first at h0; omega)
      simp only [hble,cond_true,Nat.beq_eq] at h
      rw [if_pos h0,h]
      rfl
    · have hble : Nat.ble j 4 = false := by simp [← Bool.not_eq_true]; unfold first at h0; omega
      simp only [hble,cond_false,Bool.and_eq_true,Nat.beq_eq] at h
      rw [if_neg h0,h.1.1,root_eq b hb,peak_eq hg hj 166 le_rfl]
  refine ⟨val,?_⟩
  rw [scales,right_size,rangeAll_eq]
  intro j hj
  rw [val j hj]
  have h := test j hj
  unfold RadTest at h
  by_cases h0 : j < first
  · have hble : Nat.ble j 4 = true := Nat.ble_eq.mpr (by unfold first at h0; omega)
    simp only [hble,cond_true,Nat.beq_eq] at h
    rw [if_pos h0,h]
    exact decide_eq_true rfl
  · have hble : Nat.ble j 4 = false := by simp [← Bool.not_eq_true]; unfold first at h0; omega
    simp only [hble,cond_false,Bool.and_eq_true,Nat.ble_eq] at h
    rw [if_neg h0,Bool.and_eq_true,left_size,rangeAll_eq]
    refine ⟨decide_eq_true (by omega),fun i hi => decide_eq_true ?_⟩
    rw [hg i hi j hj]
    change bar*amp*(d i j : ℤ)^2 ≤ _
    have hh : 0 ≤ 1000*(Limit.scale-b.res) := by omega
    have le : cost (d i j) ≤ price b * (r j*r j) :=
      le_trans (Nat.mul_le_mul_left _ (Nat.mul_le_mul (le_peak d j _ i hi) (le_peak d j _ i hi))) h.2
    have hi' := Int.ofNat_le.mpr le
    rw [cost_eq,Int.natCast_mul,Int.natCast_mul,price,Int.toNat_of_nonneg hh,← pow_two] at hi'
    exact hi'

#print axioms radii_ok
end TrackHigh
