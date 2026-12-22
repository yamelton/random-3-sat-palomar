module
public import SPAnalysis.CheckedCellWeights
import all SPAnalysis.CheckedCellWeights
public import SPAnalysis.CheckedDamping
import all SPAnalysis.CheckedDamping
@[expose] public section


noncomputable section
namespace SPA.Global
set_option maxRecDepth 8000

private def decayPower (a : I) : ℕ → I
  | 0 => one
  | j+1 => mul (decayPower a j) a

theorem decay_size (a : I) (j : ℕ) : (decayTable a j).size=j+1 := by
  induction j with
  | zero => rfl
  | succ j ih => simp only [decayTable,Array.size_push,ih]

private theorem decay_entry (a : I) (n j : ℕ) (hj : j≤n) :
    (decayTable a n)[j]! = decayPower a j := by
  induction n generalizing j with
  | zero =>
    have e : j=0 := by omega
    subst j
    rfl
  | succ n ih =>
    rw [decayTable]
    let t := decayTable a n
    have sz : t.size=n+1 := decay_size .. 
    have inR : j < (t.push (mul t.back! a)).size := by simp [sz]; omega
    change (t.push (mul t.back! a))[j]! = _
    rw [getElem!_pos (t.push (mul t.back! a)) j inR]
    by_cases l : j≤n
    · have lt : j<t.size := by omega
      rw [Array.getElem_push_lt lt,←getElem!_pos t j lt]; exact ih j l
    · have eqn : j=t.size := by omega
      subst j
      rw [Array.getElem_push_eq,sz,decayPower]
      congr 1
      simp only [Array.back!,sz,Nat.add_sub_cancel]
      exact ih n le_rfl

private def meshDecay := expNeg (neg (overNat SPA.pi mesh))
private theorem power_real (j : ℕ) (okP : ok (decayPower meshDecay j)=true) :
    (decayPower meshDecay j).Contains (Real.exp (-Real.pi*((j:ℝ)/mesh))) := by
  induction j with
  | zero => simpa [decayPower,one] using I.contains_whole 1
  | succ j ih =>
    have good := I.valid_factors okP
    exact advance_mesh_decay j (ih good.1) good.2

private theorem needs_power (n : ℕ) (r l u : I) (checked : ok (cellWeightBox n r l u)=true) : ok u=true := by
  by_contra! hu
  have bad (x : I) : mul x u=invalid := by simp [mul,hu]
  have err : ∀ (q : I), mul invalid q=invalid := by intro q; simp [mul,ok,invalid]
  have invalidScale (j : ℕ) : scale invalid j=invalid := by simp [scale,ok,invalid]
  have init : baseWeightBox (baseMode n) r u=invalid := by
    simp only [baseWeightBox,bad,invalidScale,divPos]; split
    · rw [show scale u 4=invalid by simp [scale,hu],err]
    · apply err
  let step (i : ℕ) (w : I) := mul w (overNat (add (rat ((baseMode n+2*i)*(baseMode n+2*i)) 4)
    (mul l l)) ((baseMode n+2*i+1)*(baseMode n+2*i+2)))
  let b := baseWeightBox (baseMode n) r u
  have repr : cellWeightBox n r l u=forIn (m:=Id) [:(n-baseMode n)/2] b (fun i w => .yield (step i w)) := rfl
  have loop := I.nat_range_invariant (fun _ w => w=invalid) step (fun i w h => by subst w; apply err)
    0 ((n-baseMode n)/2) b init
  have eqn : cellWeightBox n r l u=invalid := by
    rw [repr,Std.Legacy.Range.forIn_eq_forIn_range']; simpa [Std.Legacy.Range.size] using loop
  rw [eqn] at checked; contradiction

/-- A positive weight in the stored table suffices to certify the actual
exponential at that cell boundary, even when the argument to exp is rounded. -/
theorem stored_power_contains (n N j : ℕ) (hj : j<N) (okW : pos (modeWeights n N)[j]! = true) :
    (decayTable meshDecay N)[j+1]!.Contains (Real.exp (-Real.pi*((j+1:ℕ)/(mesh:ℝ)))) := by
  have repr : (modeWeights n N)[j]! = cellWeightBox n (rat (j+1) mesh) (rat j mesh) (decayTable meshDecay N)[j+1]! := by
    simp [modeWeights,meshDecay,getElem!_pos,Array.size_ofFn,hj]
  rw [repr] at okW
  have good := needs_power _ _ _ _ (Bool.and_eq_true_iff.mp okW).1
  rw [decay_entry _ _ _ hj] at good ⊢
  exact power_real _ good

theorem stored_weight_sound (n N j : ℕ) (hj : j<N) {t : ℝ} (lt : (j:ℝ)/mesh<t)
    (tr : t≤(j+1:ℕ)/(mesh:ℝ)) (valid : pos (modeWeights n N)[j]! = true) :
    0<(modeWeights n N)[j]!.lower ∧ (modeWeights n N)[j]!.lower≤gramWeight n t := by
  have pow := stored_power_contains n N j hj valid
  have repr : (modeWeights n N)[j]! = cellWeightBox n (rat (j+1) mesh) (rat j mesh) (decayTable meshDecay N)[j+1]! := by
    simp [modeWeights,meshDecay,getElem!_pos,Array.size_ofFn,hj]
  obtain ⟨vw,pw⟩ := Bool.and_eq_true_iff.mp valid
  have hp : (0:ℤ)<(modeWeights n N)[j]!.lo := of_decide_eq_true pw
  refine ⟨div_pos (by exact_mod_cast hp) I.unit_pos,?_⟩
  rw [repr] at vw ⊢
  have lm : (rat j mesh).Contains ((j:ℝ)/mesh) := by
    simpa using I.contains_rat (j:ℤ) mesh (by decide)
  have rm : (rat (j+1) mesh).Contains ((j+1:ℕ)/(mesh:ℝ)) := by
    simpa using I.contains_rat ((j:ℤ)+1) mesh (by decide)
  have l0 : 0≤(j:ℝ)/mesh := by positivity
  exact checked_cell_weight n l0 lt.le (l0.trans_lt lt) tr lm rm pow vw

end SPA.Global

