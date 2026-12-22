module
public import SPAnalysis.CheckedOddSeries
import all SPAnalysis.CheckedOddSeries
@[expose] public section


noncomputable section
namespace SPA
set_option maxRecDepth 8000

def PairI.IsPhase (a : PairI) (t : ℝ) := a.re.Contains (Real.cos t) ∧ a.im.Contains (Real.sin t)

theorem phase_mul {a b : PairI} {x y : ℝ} (ha : a.IsPhase x) (hb : b.IsPhase y) :
    (times a b).IsPhase (x+y) := by
  rcases ha with ⟨ac,as'⟩
  rcases hb with ⟨bc,bs⟩
  exact ⟨by rw [Real.cos_add]; exact I.contains_sub (I.contains_mul ac bc) (I.contains_mul as' bs),
    by rw [Real.sin_add,add_comm]; exact I.contains_add (I.contains_mul ac bs) (I.contains_mul as' bc)⟩

private def clipPair (z : PairI) := PairI.mk (cap z.re (-unit) unit) (cap z.im (-unit) unit)
private theorem clip_phase {z : PairI} {t : ℝ} (hz : z.IsPhase t) : (clipPair z).IsPhase t := by
  have low : ((-unit:ℤ):ℝ)/(unit:ℝ) = -1 := by simp [I.unit_pos.ne']
  have high : (unit:ℝ)/(unit:ℝ) = 1 := div_self I.unit_pos.ne'
  exact ⟨I.contains_cap hz.1 _ _ (low ▸ Real.neg_one_le_cos _) (high ▸ Real.cos_le_one _),
    I.contains_cap hz.2 _ _ (low ▸ Real.neg_one_le_sin _) (high ▸ Real.sin_le_one _)⟩

private def phaseStep (base : PairI) (j : ℕ) (a : Array PairI) :=
  a.push (clipPair (if j%2=0 then times a[j/2]! a[j/2]! else times a[j-1]! base))
private def phaseRun (base : PairI) (n : ℕ) : Array PairI :=
  forIn (m:=Id) [1:n+1] (#[PairI.mk one zero]) (fun j a => .yield (phaseStep base j a))

/-- Repeated squaring in the actual phase table encloses cos(j t) at every index. -/
theorem phases_contains {base : PairI} {t : ℝ} (hb : base.IsPhase t) (n : ℕ) :
    (phases base n).size=n+1 ∧ ∀ j≤n, (phases base n)[j]!.Contains (Real.cos ((j:ℝ)*t)) := by
  let P (j : ℕ) (a : Array PairI) := 0<j ∧ a.size=j ∧ ∀ l<j,a[l]!.IsPhase ((l:ℝ)*t)
  have init : P 1 #[PairI.mk one zero] := by
    refine ⟨by decide,rfl,?_⟩
    intro l hl; obtain rfl : l=0 := by omega
    have c : one.Contains 1 := by simpa [one] using I.contains_whole 1
    have s : zero.Contains 0 := by simpa [zero] using I.contains_whole 0
    simpa [PairI.IsPhase] using And.intro c s
  have go (j : ℕ) (a : Array PairI) (h : P j a) : P (j+1) (phaseStep base j a) := by
    obtain ⟨jp,size,old⟩ := h
    let b := clipPair (if j%2=0 then times a[j/2]! a[j/2]! else times a[j-1]! base)
    have fresh : b.IsPhase ((j:ℝ)*t) := by
      apply clip_phase
      by_cases even : j%2=0
      · rw [if_pos even]
        have eqn : j/2+j/2=j := by omega
        rw [← show ((j/2:ℕ):ℝ)*t+((j/2:ℕ):ℝ)*t=(j:ℝ)*t by rw [←add_mul,←Nat.cast_add,eqn]]
        exact phase_mul (old _ (by omega)) (old _ (by omega))
      · rw [if_neg even]
        have eqn : j-1+1=j := by omega
        have eqR : ((j-1:ℕ):ℝ)+1=(j:ℝ) := by exact_mod_cast eqn
        rw [← show ((j-1:ℕ):ℝ)*t+t=(j:ℝ)*t by rw [←eqR]; ring]
        exact phase_mul (old _ (by omega)) hb
    refine ⟨by omega,by simp [phaseStep,size],?_⟩
    intro l hl
    change (a.push b)[l]!.IsPhase _
    rw [getElem!_pos _ l (by simp [size]; omega)]
    by_cases lt : l<a.size
    · rw [Array.getElem_push_lt lt,←getElem!_pos a l lt]; exact old _ (size ▸ lt)
    · obtain rfl : l=a.size := by omega
      rw [Array.getElem_push_eq,size]; exact fresh
  have run : P (1+n) (phaseRun base n) := by
    unfold phaseRun; rw [Std.Legacy.Range.forIn_eq_forIn_range']
    simpa only [Std.Legacy.Range.size,Nat.add_sub_cancel_right,Nat.add_sub_cancel,Nat.div_one] using
      I.nat_range_invariant P _ go 1 n _ init
  have rep : phases base n=(phaseRun base n).map (·.re) := rfl
  have size : (phaseRun base n).size=1+n := run.2.1
  rw [rep]; refine ⟨by simp [size,Nat.add_comm],?_⟩
  intro j hj
  have lt : j<(phaseRun base n).size := by omega
  have entry : ((phaseRun base n).map (·.re))[j]! = (phaseRun base n)[j]!.re := by
    simp [getElem!_pos,Array.size_map,lt]
  rw [entry]; exact (run.2.2 j (by omega)).1

end SPA
