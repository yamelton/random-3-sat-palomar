module
public import CertifiedDecision
public import ThreeSat.Discount.Caps
import all ThreeSat.Discount.Caps
public meta import ThreeSat.Discount.Caps
public import ThreeSat.Bands.Allowance
import all ThreeSat.Bands.Allowance
public meta import ThreeSat.Bands.Allowance
public import ThreeSat.Curvature.Columns
import all ThreeSat.Curvature.Columns
public meta import ThreeSat.Curvature.Columns
@[expose] public section


/-! The retained grid includes all midpoint samples through
frequency nine on the modes numbered zero through twenty. -/
open MeasureTheory Set Real Finset Filter ThreeSat.Stability ThreeSat.Info
open scoped ComplexConjugate NNReal Classical Topology
noncomputable section

namespace ThreeSat.Discount

open ThreeSat.Tree ThreeSat.Thin ThreeSat.Extremum ThreeSat.Mellin

open ThreeSat.Polarized

open ThreeSat.Coordinate ThreeSat.Analytic
open Complex (I)

open ThreeSat.Hardy ThreeSat.Reference ThreeSat.Quadrature Metric

open ThreeSat.Enclosure
set_option exponentiation.threshold 1024

open ThreeSat.Mesh ThreeSat.Blind


def points := (List.range G).flatMap block
def retained : Finset Pick := points.toFinset

theorem sample_nodup (i : Nat) : (block i).Nodup := by
  rw [block]
  split
  · exact List.nodup_singleton _
  apply List.Nodup.map _ List.nodup_range
  intro x y he
  have ht := congrArg Prod.snd he
  dsimp only at ht
  omega

def owner (p : Nat × Int) : Nat :=
  if p.1 < 8 then 360*p.1 + (p.2+180).toNat else p.1 - 8 + 2880

def ownerCheck := (List.range G).all fun i => (block i).all fun p => decide (owner p = i)

private theorem from_owners (ok : ownerCheck = true) : points.Nodup := by
  apply List.nodup_flatMap.mpr
  have own : ∀ i ∈ List.range G, ∀ p ∈ block i, owner p = i := by
    simpa [ownerCheck,List.all_eq_true] using ok
  refine ⟨fun i _ => sample_nodup i, ?_⟩
  refine List.Pairwise.imp_of_mem ?_ (List.nodup_range (n:=G))
  intro i j hi hj hne p hpi hpj
  exact hne ((own i hi p hpi).symm.trans (own j hj p hpj))

theorem clean : points.Nodup := by
  apply from_owners
  record_decision
theorem count : points.length = 7560 := by record_decision

theorem block_mode {i : ℕ} (hi : i < G) : mode i ≤ 20 := by
  unfold G at hi
  unfold mode; split <;> omega

theorem index_bounds (i : ℕ) : -180 ≤ index i ∧ index i < 180 := by
  unfold index; split <;> omega

theorem mode_low {i : ℕ} (hi : mode i < 8) : i < 2880 := by
  unfold mode at hi
  split at hi <;> omega

theorem in_mode {i : ℕ} {p : Pick} (hp : p ∈ block i) : p.1 = mode i := by
  unfold block at hp
  split at hp
  · rw [List.mem_singleton.mp hp]; rfl
  obtain ⟨x,_,hx⟩ := List.mem_map.mp hp
  rw [← hx]

theorem fixed {i : ℕ} {p : Pick} (hp : p ∈ block i) (hi : mode i < 8) :
    p = coord i := by
  rw [block,if_pos (mode_low hi)] at hp
  exact List.mem_singleton.mp hp

theorem position {i : ℕ} {p : Pick} (hp : p ∈ block i) : -180 ≤ p.2 ∧ p.2 < 180 := by
  unfold block at hp
  split at hp
  · rw [List.mem_singleton.mp hp]
    exact index_bounds _
  obtain ⟨x,hx,h⟩ := List.mem_map.mp hp
  rw [List.mem_range] at hx
  rw [← h]
  dsimp only; omega

theorem grid_bounds {i : ℕ} {p : Pick} (hp : p ∈ block i) :
    |Weights.Grid 20 p| ∈ Icc (1/1000:ℝ) 9 := by
  have hw := position hp
  have hn : (-180:ℝ) ≤ p.2 := by exact_mod_cast hw.1
  have hu : (p.2:ℝ) ≤ 179 := by exact_mod_cast (show p.2 ≤ 179 by omega)
  rw [Weights.Grid,abscissa,Set.mem_Icc,le_abs,abs_le]
  push_cast
  refine ⟨?_,by constructor <;> linarith⟩
  rcases le_or_gt 0 p.2 with he|he
  · left; linarith [show (0:ℝ) ≤ p.2 by exact_mod_cast he]
  right; linarith [show (p.2:ℝ) ≤ -1 by exact_mod_cast (show p.2 ≤ -1 by omega)]

theorem coord_mode (i : ℕ) : coord i ∈ block i := by
  rw [block]
  split
  · simp
  refine List.mem_map.mpr ⟨180,by simp,?_⟩
  simp [coord,index, *]

theorem group_sum {R : Type*} [AddCommMonoid R] (f : Pick → R) :
    ∑ p ∈ retained, f p = ∑ i ∈ range G, ((block i).map f).sum := by
  rw [retained,List.sum_toFinset _ clean,points,List.map_flatMap]
  have he (L : List ℕ) :
      (L.flatMap (fun x => (block x).map f)).sum = (L.map fun x => ((block x).map f).sum).sum := by
    induction L with
    | nil => simp
    | cons x L ih => simp [ih]
  rw [he,← List.sum_toFinset _ List.nodup_range,List.toFinset_range]

end ThreeSat.Discount
