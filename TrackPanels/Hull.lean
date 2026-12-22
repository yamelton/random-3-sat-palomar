module
public import TrackPanels.Profile
import all TrackPanels.Profile
@[expose] public section


/-! The interval hull encloses every row in the group. -/
namespace TrackPanels
open SPA SPA.Global SPA.ThreeBox
open SurveyPropagation.TrialLaw (Face faceLow faceHigh)

set_option maxHeartbeats 1500000
set_option maxRecDepth 8192

variable {k i j s n : ℕ} {a b : Box}

structure Support (a : Box) : Prop where
  size : a.size=64
  nonneg : ∀ j < 64, 0≤a[j]!.lo
  first : 0 < a[0]!.lo

def Spans (a : Box) (k i : ℕ) :=
  ∀ j < 64, qLo a[j]! ≤ faceLow (faces k i)[j]! D ∧
    faceHigh (faces k i)[j]! D ≤ qHi a[j]!

theorem Valid.support (v : Valid k) (hi : i<count k) : Support (outer (row k i)) := by
  let p := row k i
  refine ⟨by simp [outer],?_,?_⟩
  · intro j hj
    rw [outer_get _ hj]
    simp only [outside,lo,rat,if_pos (show (0:ℤ) < D by decide)]
    exact Int.ediv_nonneg (Int.mul_nonneg (Int.natCast_nonneg _) I.int_unit_pos.le) (Int.natCast_nonneg _)
  · have e := (v.passes hi).2.1
    let floor := if k=3 then rat 2 5 else rat 9 20
    have h : below floor (lowerPt (outside p 0))=true := (Bool.and_eq_true_iff.mp
      (Bool.and_eq_true_iff.mp e).1).1
    have hp : 1 < floor.hi := by unfold floor; split <;> decide
    simp only [below,Bool.and_eq_true,decide_eq_true_eq] at h
    rw [outer_get _ (by decide : 0<64)]
    change 0 < (outside p 0).lo
    have l := h.2
    unfold lowerPt at l
    split at l
    · exact lt_trans (by omega : (0:ℤ)<floor.hi) l
    · change floor.hi < 1 at l
      omega

theorem row_spans (k i : ℕ) : Spans (outer (row k i)) k i := by
  intro j hj
  have f := fits k i hj
  exact ⟨f.2.1,f.2.2.1⟩

def join (a b : Box) : Box := a.mapIdx fun j v =>
  ⟨min v.lo b[j]!.lo,max v.hi b[j]!.hi⟩

theorem join_get (ha : Support a) (b : Box) (hj : j<64) :
    (join a b)[j]! = ⟨min a[j]!.lo b[j]!.lo,max a[j]!.hi b[j]!.hi⟩ := by
  have lt : j<a.size := by rwa [ha.size]
  rw [join,getElem!_pos _ j (by rwa [Array.size_mapIdx]),Array.getElem_mapIdx,
    getElem!_pos a j lt]

theorem Support.joined (ha : Support a) (hb : Support b) : Support (join a b) := by
  refine ⟨by simp [join,ha.size],?_,?_⟩
  · intro j hj
    rw [join_get ha _ hj]
    exact le_min (ha.nonneg j hj) (hb.nonneg j hj)
  · rw [join_get ha _ (by decide : 0<64)]
    exact lt_min ha.first hb.first

theorem joined_spans (ha : Support a) (f : Spans a k i ∨ Spans b k i) :
    Spans (join a b) k i := by
  intro j hj
  rw [join_get ha _ hj]
  rcases f with f|f
  · refine ⟨le_trans ?_ (f j hj).1,le_trans (f j hj).2 ?_⟩
    · apply (div_le_div_iff_of_pos_right unit_pos).mpr
      exact Int.cast_le.mpr (min_le_left _ _)
    · apply (div_le_div_iff_of_pos_right unit_pos).mpr
      exact Int.cast_le.mpr (le_max_left _ _)
  · refine ⟨le_trans ?_ (f j hj).1,le_trans (f j hj).2 ?_⟩
    · apply (div_le_div_iff_of_pos_right unit_pos).mpr
      exact Int.cast_le.mpr (min_le_right _ _)
    · apply (div_le_div_iff_of_pos_right unit_pos).mpr
      exact Int.cast_le.mpr (le_max_right _ _)

def accum (k s : ℕ) : ℕ → Box
  | 0 => outer (row k s)
  | n+1 => join (accum k s n) (outer (row k (s+n+1)))

theorem Valid.accum (v : Valid k) (h : s+n<count k) :
    Support (TrackPanels.accum k s n) ∧
      ∀ i, s ≤ i → i ≤ s+n → Spans (TrackPanels.accum k s n) k i := by
  induction n with
  | zero =>
    rw [TrackPanels.accum]
    exact ⟨v.support h,fun i l r => by rw [show i=s by omega]; exact row_spans k s⟩
  | succ n ih =>
    obtain ⟨ha,hb⟩ := ih (by omega)
    rw [TrackPanels.accum]
    refine ⟨ha.joined (v.support (by omega)),?_⟩
    intro i l r
    apply joined_spans ha
    by_cases q : i≤ s+n
    · exact Or.inl (hb i l q)
    · right
      rw [show i=s+n+1 by omega]
      exact row_spans _ _

theorem runHull (hn : 0<n) (h : s+n≤count k) :
    forIn (m:=Option) [s+1:s+n] (domains k)[s]!.box (hullStep (domains k)) =
      some (accum k s (n-1)) := by
  let a := fun i => accum k s (i-(s+1))
  have e := run (hullStep (domains k)) a (s+1) (n-1) (by
    intro i l r
    have hi : i<count k := by omega
    unfold a hullStep
    rw [domain_get hi,show i+1-(s+1)=i-(s+1)+1 by omega,accum,
      show s+(i-(s+1))+1=i by omega]
    rfl)
  have size : ([s+1:s+n] : Std.Legacy.Range).size=n-1 := by simp [Std.Legacy.Range.size]; omega
  rw [Std.Legacy.Range.forIn_eq_forIn_range',size,domain_get (by omega : s<count k)]
  simpa only [a,Nat.sub_self,Nat.add_sub_cancel_left,accum,domain] using e

end TrackPanels

