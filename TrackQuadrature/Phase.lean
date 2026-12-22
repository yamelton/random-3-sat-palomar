module
public import TrackQuadrature.Header
import all TrackQuadrature.Header
public import SPAnalysis.CheckedCis
import all SPAnalysis.CheckedCis
public import SPAnalysis.PhaseTable
import all SPAnalysis.PhaseTable
@[expose] public section


/-! Indexed evaluation of the phase table. Even indices use one doubling,
odd indices use the preceding even entry and the base. -/
namespace TrackQuadrature
open SPA
set_option maxHeartbeats 800000
set_option maxRecDepth 8192
set_option exponentiation.threshold 512


def smaller (a b : ℕ) := a-(a-b)
theorem smaller_cast (a b : ℕ) : (smaller a b:ℤ) = min (a:ℤ) (b:ℤ) := by
  unfold smaller
  omega

def A.clip (a : A) : A :=
  ⟨⟨a.l.pos,smaller a.l.neg U⟩,⟨smaller a.h.pos U,a.h.neg⟩⟩

theorem A.R.clip {a : A} {x : I} (hx : A.R a x) (h : ok (cap x (-unit) unit) = true) :
    A.R a.clip (cap x (-unit) unit) := by
  have huge := up
  refine ⟨h,?_,?_⟩
  all_goals
    simp only [A.clip,cap,hx.good,if_true]
    rw [D.val]
    simp only [smaller_cast,D.pos_val,D.neg_val,castU,hx.lo,hx.hi]
    omega

def C.clip (a : C) : C := ⟨a.re.clip,a.im.clip⟩
def clipPair (x : PairI) : PairI := ⟨cap x.re (-unit) unit,cap x.im (-unit) unit⟩
theorem C.R.clip {a : C} {x : PairI} (hx : C.R a x) {t : ℝ} (h : (clipPair x).IsPhase t) :
    C.R a.clip (clipPair x) :=
  ⟨hx.re.clip (I.valid_of_contains h.1),hx.im.clip (I.valid_of_contains h.2)⟩

private theorem phase_clip {x : PairI} {t : ℝ} (h : x.IsPhase t) :
    (clipPair x).IsPhase t := by
  have lo : ((-unit:ℤ):ℝ)/(unit:ℝ) = -1 := by simp [I.unit_pos.ne']
  have hi : (unit:ℝ)/(unit:ℝ) = 1 := div_self I.unit_pos.ne'
  exact ⟨I.contains_cap h.1 _ _ (lo ▸ Real.neg_one_le_cos _) (hi ▸ Real.cos_le_one _),
    I.contains_cap h.2 _ _ (lo ▸ Real.neg_one_le_sin _) (hi ▸ Real.sin_le_one _)⟩

/-- A reference recurrence in the original interval arithmetic. -/
def phaseAt (x : PairI) (j : ℕ) : PairI :=
  if j=0 then ⟨one,zero⟩ else
  if j%2=0 then clipPair (times (phaseAt x (j/2)) (phaseAt x (j/2)))
  else clipPair (times (phaseAt x (j-1)) x)
termination_by j
decreasing_by all_goals omega

theorem phaseAt_valid {x : PairI} {t : ℝ} (h : x.IsPhase t) (j : ℕ) :
    ∃ r, (phaseAt x j).IsPhase r := by
  induction j using Nat.strong_induction_on with
  | h j ih =>
    rw [phaseAt]
    split
    · have a : one.Contains 1 := by simpa [one] using I.contains_whole 1
      have b : zero.Contains 0 := by simpa [zero] using I.contains_whole 0
      exact ⟨0,by simpa [PairI.IsPhase] using And.intro a b⟩
    split
    · obtain ⟨_,q⟩ := ih (j/2) (by omega)
      exact ⟨_,phase_clip (phase_mul q q)⟩
    · obtain ⟨_,q⟩ := ih (j-1) (by omega)
      exact ⟨_,phase_clip (phase_mul q h)⟩

private def phaseStep (x : PairI) (j : ℕ) (s : Array PairI) :=
  s.push (clipPair (if j%2=0 then times s[j/2]! s[j/2]! else times s[j-1]! x))

private def phaseRun (x : PairI) (n : ℕ) : Array PairI :=
  forIn (m:=Id) [1:n+1] (#[PairI.mk one zero]) (fun j s => .yield (phaseStep x j s))

theorem phaseAt_eq (x : PairI) (n j : ℕ) (hj : j ≤ n) :
    (phases x n)[j]! = (phaseAt x j).re := by
  let P (k : ℕ) (s : Array PairI) := 0 < k ∧ s.size = k ∧ ∀ i<k, s[i]! = phaseAt x i
  have init : P 1 #[PairI.mk one zero] := by
    refine ⟨by decide,rfl,?_⟩
    intro i hi
    obtain rfl : i=0 := by omega
    rw [phaseAt,if_pos rfl]
    rfl
  have go (k : ℕ) (s : Array PairI) (h : P k s) : P (k+1) (phaseStep x k s) := by
    obtain ⟨pos,size,old⟩ := h
    let y := clipPair (if k%2=0 then times s[k/2]! s[k/2]! else times s[k-1]! x)
    have fresh : y = phaseAt x k := by
      unfold y
      rw [phaseAt,if_neg pos.ne']
      split
      · rw [old (k/2) (by omega)]
      · rw [old (k-1) (by omega)]
    refine ⟨by omega,by simp [phaseStep,size],?_⟩
    intro i hi
    change (s.push y)[i]! = _
    rw [getElem!_pos _ i (by simp [size]; omega)]
    by_cases lt : i<s.size
    · rw [Array.getElem_push_lt lt,←getElem!_pos s i lt]
      exact old i (by omega)
    obtain rfl : i=s.size := by omega
    rw [Array.getElem_push_eq,size]
    exact fresh
  have run : P (1+n) (phaseRun x n) := by
    unfold phaseRun
    rw [Std.Legacy.Range.forIn_eq_forIn_range']
    simpa only [Std.Legacy.Range.size,Nat.add_sub_cancel_right,Nat.add_sub_cancel,Nat.div_one] using
      I.nat_range_invariant P _ go 1 n _ init
  have he : phases x n=(phaseRun x n).map (·.re) := rfl
  have size := run.2.1
  have lt : j < (phaseRun x n).size := by omega
  rw [he,getElem!_pos _ j (by simp [lt]),Array.getElem_map,←getElem!_pos _ j lt,run.2.2 _ (by omega)]

def phaseDouble (a : C) := (a.times a).clip
def phaseOdd (a base : C) := (a.times base).clip

def phaseN (x : C) (j : ℕ) : ℕ → C
  | 0 => C.one
  | t+1 =>
      if j=0 then C.one else
      let p := if j<2 then C.one else phaseDouble (phaseN x (j/2) t)
      if j%2=0 then p else phaseOdd p x
termination_by structural t => t

theorem phaseN_ok {a : C} {x : PairI} (hx : C.R a x) {r : ℝ} (h : x.IsPhase r)
    (j t : ℕ) (bound : j < 2^t) : C.R (phaseN a j t) (phaseAt x j) := by
  induction t generalizing j with
  | zero =>
    have hj : j=0 := by simpa using bound
    rw [hj,phaseAt,if_pos rfl,phaseN]
    exact C.R.one
  | succ t ih =>
    rw [phaseN]
    by_cases z : j=0
    · rw [if_pos z,z,phaseAt,if_pos rfl]
      exact C.R.one
    rw [if_neg z]
    let p := if j<2 then C.one else phaseDouble (phaseN a (j/2) t)
    have mid : C.R p (phaseAt x (j/2*2)) := by
      unfold p
      by_cases one : j<2
      · rw [if_pos one,show j/2*2=0 by omega,phaseAt,if_pos rfl]
        exact C.R.one
      rw [if_neg one,phaseAt,if_neg (by omega : j/2*2 ≠ 0),if_pos (by omega : j/2*2%2 = 0),
        Nat.mul_div_cancel _ (by decide : 0<2)]
      have q := ih (j/2) ((Nat.div_lt_iff_lt_mul (by decide)).mpr (by rwa [pow_succ] at bound))
      obtain ⟨s,w⟩ := phaseAt_valid h (j/2)
      exact (q.times q).clip (phase_clip (phase_mul w w))
    by_cases even : j%2=0
    · rw [if_pos even]
      rw [show j/2*2 = j by omega] at mid
      exact mid
    · rw [if_neg even,phaseAt,if_neg z,if_neg even]
      rw [show j/2*2 = j-1 by omega] at mid
      obtain ⟨_,w⟩ := phaseAt_valid h (j-1)
      exact (mid.times hx).clip (phase_clip (phase_mul w h))

def angle (j : ℕ) (a : M) := (phaseN a.base j 11).re

theorem angle_ok {a : M} {x : Mark} (hx : M.R a x) (j : ℕ) (hj : j < 1025) :
    A.R (angle j a) x.cosines[j]! := by
  obtain ⟨t,pt,hi,base,eq⟩ := hx.trig
  have hab : absI t = t := by simp [absI,pt.good,pt.nn]
  have h : (cisUnit t).IsPhase t.lower := cis_of_bound (present pt.good) (by rwa [hab])
  rw [eq,phaseAt_eq _ _ _ (by omega)]
  exact (phaseN_ok base h j 11 (by omega)).re

end TrackQuadrature
