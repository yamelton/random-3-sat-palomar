module
public import SPAnalysis.CheckedExpNeg
import all SPAnalysis.CheckedExpNeg
public import EndpointAudit.MarkGuards
import all EndpointAudit.MarkGuards
@[expose] public section


/-! One scalar certificate suffices for all 1024 mesh guards.
The upper bound is preserved by both the odd and even updates.
The integer slack of 16 keeps the rounded product in the first
denominator strictly positive. -/
namespace K3Mesh
open SPA
set_option maxRecDepth 8192
set_option maxHeartbeats 800000

def root : I := expNeg (neg (overNat pi 16))
def cutoff : ℤ := unit * 7 / 8
def seed : Bool := ok root && decide (0 ≤ root.lo ∧ root.hi ≤ cutoff)

private theorem up : 0 < unit := by decide
private theorem cu : cutoff ≤ unit := by decide
private theorem slack : 16 ≤ unit - cutoff := by decide

private def Safe (u : I) (b : ℤ) := ok u = true ∧ 0 ≤ u.lo ∧ u.hi ≤ b

private theorem realize {x : I} (h : ok x = true) : x.Contains x.lower := by
  refine ⟨le_rfl,div_le_div_of_nonneg_right ?_ I.unit_pos.le⟩
  simp only [ok,decide_eq_true_eq] at h
  exact_mod_cast h

private theorem mul_eq {x y : I} (hx : ok x = true) (hy : ok y = true)
    (hx' : 0 ≤ x.lo) (hy' : 0 ≤ y.lo) :
    mul x y = ⟨x.lo*y.lo/unit,ceilDiv (x.hi*y.hi) unit⟩ := by
  simp [mul,hx,hy,hx',hy']

private theorem keep {x y : I} (hx : Safe x unit) (hy : Safe y cutoff) :
    Safe (mul x y) cutoff := by
  have ha := I.valid_of_contains (I.contains_mul (realize hx.1) (realize hy.1))
  refine ⟨ha,?_⟩
  rw [mul_eq hx.1 hy.1 hx.2.1 hy.2.1]
  have hv : y.lo ≤ y.hi := of_decide_eq_true hy.1
  refine ⟨Int.ediv_nonneg (Int.mul_nonneg hx.2.1 hy.2.1) up.le,?_⟩
  change -(-(x.hi*y.hi) / unit) ≤ cutoff
  apply neg_le.mp
  apply Int.le_ediv_of_mul_le up
  rw [neg_mul,neg_le_neg_iff,mul_comm cutoff]
  exact mul_le_mul hx.2.2 hy.2.2 (hy.2.1.trans hv) up.le

private theorem relax {x : I} (h : Safe x cutoff) : Safe x unit :=
  ⟨h.1,h.2.1,h.2.2.trans cu⟩

private theorem start : Safe one unit := by unfold Safe; decide +kernel

private theorem pos_mul {x y : I} (hx : ok x = true) (hy : ok y = true)
    (hx' : unit / 16 ≤ x.lo) (hy' : 16 ≤ y.lo) : 0 < (mul x y).lo := by
  have hp : (0 : ℤ) ≤ unit / 16 := by decide
  rw [mul_eq hx hy (hp.trans hx') (by omega)]
  have he : unit = unit / 16 * 16 := by decide
  change 0 < x.lo * y.lo / unit
  exact Int.le_ediv_of_mul_le up (by
    rw [zero_add,one_mul]
    exact he.trans_le (mul_le_mul hx' hy' (by decide) (hp.trans hx')))

private theorem guard (j : ℕ) (hj : 0 < j) (h : Safe decayGrid[j]! cutoff) :
    meshGuard j = true := by
  let u := decayGrid[j]!
  have hu : u.Contains u.lower := realize h.1
  have h1 := I.contains_whole 1
  have h1' : one.Contains 1 := by simpa [one] using h1
  have h2 := I.contains_mul hu hu
  have h3 := I.contains_sub h1' h2
  have h4 := I.contains_rat (j:ℤ) 16 (by decide)
  have h5 := I.contains_add h1' h2
  have hs := I.contains_scale hu 4
  have hh : Safe (mul u u) cutoff := keep (relax h) h
  have ho : ok (neg (mul u u)) = true := I.valid_of_contains (I.contains_neg h2)
  have hp : 16 ≤ (sub one (mul u u)).lo := by
    rw [sub,add,if_pos (Bool.and_eq_true_iff.mpr ⟨start.1,ho⟩)]
    change 16 ≤ one.lo + -(mul u u).hi
    rw [← sub_eq_add_neg,show one.lo = unit by simp [one, whole]]
    exact slack.trans (sub_le_sub_left hh.2.2 _)
  have hq : unit / 16 ≤ (rat (j:ℤ) 16).lo := by
    rw [rat,if_pos (by decide : (16:ℤ) > 0)]
    exact Int.ediv_le_ediv (by decide) (le_mul_of_one_le_left up.le (by omega))
  have hr : 0 < (add one (mul u u)).lo := by
    rw [add,if_pos (Bool.and_eq_true_iff.mpr ⟨start.1,hh.1⟩)]
    exact add_pos_of_pos_of_nonneg (by change 0 < one.lo; simp [one,whole,up]) hh.2.1
  exact Bool.and_eq_true_iff.mpr
    ⟨I.valid_of_contains (I.contains_divPos hs (I.contains_mul h4 h3)
      (pos_mul (I.valid_of_contains h4) (I.valid_of_contains h3) hq hp)),
    I.valid_of_contains (I.contains_divPos hs h5 hr)⟩

private def step (j : ℕ) (xs : Array I) := xs.push
  (if j%2 = 0 then mul xs[j/2]! xs[j/2]! else mul xs[j-1]! root)

private def RangeOK (j : ℕ) (xs : Array I) : Prop :=
  0 < j ∧ xs.size = j ∧ ∀ i < j, Safe xs[i]! (if i=0 then unit else cutoff)

private theorem next (hb : Safe root cutoff) (j : ℕ) (xs : Array I)
    (h : RangeOK j xs) : RangeOK (j+1) (step j xs) := by
  obtain ⟨hj,hs,hh⟩ := h
  let v := if j%2 = 0 then mul xs[j/2]! xs[j/2]! else mul xs[j-1]! root
  have hv : Safe v cutoff := by
    unfold v
    split
    · have hp := hh (j/2) (by omega)
      rw [if_neg (by omega : j/2 ≠ 0)] at hp
      exact keep (relax hp) hp
    · have hp := hh (j-1) (by omega)
      apply keep _ hb
      split at hp
      · exact hp
      · exact relax hp
  refine ⟨by omega,by simp [step,hs],?_⟩
  intro i hi
  change Safe (xs.push v)[i]! _
  rw [getElem!_pos (xs.push v) i (by simp [hs]; omega)]
  by_cases lt : i < xs.size
  · rw [Array.getElem_push_lt lt,← getElem!_pos xs i lt]
    exact hh i (lt.trans_eq hs)
  have he : i = xs.size := by omega
  rw [if_neg (by omega : i ≠ 0)]
  subst i
  rw [Array.getElem_push_eq]
  exact hv

private theorem grid (hb : Safe root cutoff) : RangeOK 1025 decayGrid := by
  have init : RangeOK 1 #[one] := by
    refine ⟨by decide,rfl,?_⟩
    intro i hi
    obtain rfl : i = 0 := by omega
    exact start
  have he : decayGrid = forIn (m:=Id) [1:1025] #[one] (fun j xs => .yield (step j xs)) := rfl
  rw [he,Std.Legacy.Range.forIn_eq_forIn_range']
  exact I.nat_range_invariant RangeOK step (next hb) 1 1024 _ init

theorem sufficient (h : seed = true) :
    decide (ok (expNeg (neg (overNat pi 16))) = true ∧
      ((List.range 1024).all fun i => meshGuard (i+1)) = true) = true := by
  obtain ⟨h₁,h₂⟩ := Bool.and_eq_true_iff.mp h
  have ha := grid ⟨h₁,of_decide_eq_true h₂⟩
  refine decide_eq_true ⟨h₁,List.all_eq_true.mpr ?_⟩
  intro i hi
  have hi' := List.mem_range.mp hi
  exact guard (i+1) (by omega) (by simpa using ha.2.2 (i+1) (by omega))

end K3Mesh
