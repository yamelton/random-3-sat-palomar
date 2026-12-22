module
public import TrackPanels.Domain
import all TrackPanels.Domain
@[expose] public section


/-! A single rational upper envelope for all 56 rows. At an omitted order
we use the larger of the two neighboring upper estimates. We check the
integer comparisons and total independently of the interpolation proof. -/
namespace TrackPanels
open SPA SPA.Global SPA.ThreeBox
open SurveyPropagation.TrialLaw (Face faceLow faceHigh)

set_option maxHeartbeats 1500000
set_option maxRecDepth 8192

def ticks : Array ℕ :=
  #[996,645,472,369,301,253,217,189,167,149,134,122,111,102,95,88,82,76,71,67,63,60,
    56,54,48,44,40,37,34,32,30,28,26,24,23,22,19,17,16,15,14,13,12,11,10,10,9,9,8,
    7,7,6,6,5,5,5,4,4,4,4,3,3,3,3]

def tickRow (k i : ℕ) := (List.range 64).all fun j =>
  decide ((row k i).upper[j]! * 2048 ≤ ticks[j]! * D)

def tickFamily (k : ℕ) := (List.range (count k)).all (tickRow k)

def quota (j : ℕ) : ℕ :=
  let s := segments[j]!
  max ticks[s.l]! ticks[s.u]!

def partialQuota : ℕ → ℕ
  | 0 => 0
  | n+1 => partialQuota n + quota n

def tickSegment (j : ℕ) :=
  decide (quota j * (j+1) ≤ 2048) &&
    (if j=0 then decide (2*quota j ≤ 2048 ∧ segments[j]!.l = 0 ∧ segments[j]!.u = 0) else true)

def tickTotal := (List.range headSize).all tickSegment && decide (partialQuota headSize ≤ 7168)
def room (j : ℕ) : ℚ := (quota j:ℚ)/2048

structure Profile : Prop where
  three : tickFamily 3 = true
  four : tickFamily 4 = true
  bound : tickTotal = true
  shape : ∀ j : Fin 256, segmentTest (j+1)=true

variable {k i j : ℕ}

namespace Profile
variable (p : Profile)
include p

theorem limit (hj : j<headSize) : quota j * (j+1) ≤ 2048 :=
  of_decide_eq_true (Bool.and_eq_true_iff.mp
    (List.all_eq_true.mp (Bool.and_eq_true_iff.mp p.bound).1 _ (List.mem_range.mpr hj))).1

theorem first : 2*quota 0 ≤ 2048 ∧ segments[0]!.l = 0 ∧ segments[0]!.u = 0 := by
  have t := List.all_eq_true.mp (Bool.and_eq_true_iff.mp p.bound).1 0 (List.mem_range.mpr (by decide))
  exact of_decide_eq_true (Bool.and_eq_true_iff.mp t).2

theorem room_le_one (hj : j<headSize) : room j ≤ 1 := by
  have h : quota j ≤ 2048 :=
    (Nat.le_mul_of_pos_right _ (Nat.succ_pos j)).trans (p.limit hj)
  rw [room,div_le_iff₀ (by norm_num),one_mul]
  exact_mod_cast h

theorem room_cap (k : ℕ) (hj : j<headSize) :
    room j ≤ (groupCap k-1)/(2*((j:ℚ)+1)) := by
  have h : (quota j:ℚ)*((j:ℚ)+1) ≤ 2048 := by exact_mod_cast p.limit hj
  rw [room,le_div_iff₀ (by positivity)]
  have g : (3:ℚ) ≤ groupCap k := by unfold groupCap; split <;> norm_num
  linarith only [h,g]

theorem mass : ∑ j ∈ Finset.range headSize,room j ≤ 7/2 := by
  have e (n : ℕ) : ∑ j ∈ Finset.range n,room j = (partialQuota n:ℚ)/2048 := by
    induction n with
    | zero => simp [partialQuota]
    | succ n ih => rw [Finset.sum_range_succ,ih,partialQuota,Nat.cast_add,add_div]; rfl
  have h : partialQuota headSize ≤ 7168 := of_decide_eq_true (Bool.and_eq_true_iff.mp p.bound).2
  rw [e,div_le_iff₀ (by norm_num)]
  norm_num
  exact_mod_cast h

theorem high (v : Valid k) (hi : i<count k) (hj : j<64) :
    faceHigh (faces k i)[j]! D ≤ (ticks[j]!:ℚ)/2048 := by
  have f : tickFamily k = true := by rcases v.small with rfl|rfl; exact p.three; exact p.four
  have r := List.all_eq_true.mp f i (List.mem_range.mpr hi)
  have z := of_decide_eq_true (List.all_eq_true.mp r j (List.mem_range.mpr hj))
  rw [faces_get k i hj]
  change ((row k i).upper[j]!:ℚ)/D ≤ _
  rw [div_le_div_iff₀ (by norm_num [D]) (by norm_num)]
  exact_mod_cast z

end Profile

theorem Valid.strict (v : Valid k) (hi : i<count k) (hj : j<64) :
    0 < faceHigh (faces k i)[j]! D ∧
    faceLow (faces k i)[j]! D < faceHigh (faces k i)[j]! D := by
  have x := (v.passes hi).2.2.1 j hj
  simp only [rowOK,Bool.and_eq_true,decide_eq_true_eq] at x
  rw [faces_get k i hj]
  have h : (0:ℚ)<D := by norm_num [D]
  change 0 < ((row k i).upper[j]!:ℚ)/D ∧ ((row k i).lower[j]!:ℚ)/D < _
  exact ⟨div_pos (by exact_mod_cast (Nat.zero_le _).trans_lt x.1) h,
    (div_lt_div_iff_of_pos_right h).mpr (by exact_mod_cast x.1)⟩

end TrackPanels
