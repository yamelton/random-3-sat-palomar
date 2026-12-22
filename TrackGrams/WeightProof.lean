module
public import TrackGrams.RawWeights
import all TrackGrams.RawWeights
public import TrackGrams.Flatten
import all TrackGrams.Flatten
public import TrackGrams.CellBound
import all TrackGrams.CellBound
@[expose] public section


namespace TrackGrams
open SPA SPA.Global SPA.Global.Reference SPA.ThreeBox
set_option maxHeartbeats 600000
set_option maxRecDepth 8192

open OrbitPanel (R Z ratio iter scalars)

theorem decay_exact : meshDecay.asI = expNeg (neg (overNat pi mesh)) := by
  rw [meshDecay,OrbitPanel.Exponential.fast_eq,R.neg_eq,R.over_eq,OrbitPanel.scalars_exact.angle]

theorem decay_literal {d : Decays} (h : d.test=true) {n : ℕ} (hn : n≤768) :
    decayTable (expNeg (neg (overNat pi mesh))) n = row (fun j => (d.get j).asI) (n+1) := by
  obtain ⟨B,S⟩ := Bool.and_eq_true_iff.mp h
  induction n with
  | zero =>
    rw [decayTable,row_succ,row_zero,(R.same_iff _ _).mp B,R.asI_one]
    rfl
  | succ n ih =>
    have E := (R.same_iff _ _).mp (test_all S n hn)
    rw [R.mul_eq,decay_exact] at E
    rw [decayTable,ih (by omega),row_succ _ (n+1)]
    rw [row_succ _ n,Array.back!_push]
    rw [←E]

theorem base_weight_eq (n : ℕ) (t u : R) :
    (weightBase n t u).asI=baseWeightBox n t.asI u.asI := by
  simp only [weightBase,baseWeightBox]
  split <;> simp only [R.divP_eq,R.scale_eq,R.add_eq,R.sub_eq,R.mul_eq,R.asI_one]

theorem weight_step_eq (n : ℕ) (left : R) (i : ℕ) (w : R) :
    (weightStep n left i w).asI =
      mul w.asI (overNat (add (rat (↑((n+2*i)*(n+2*i)):ℤ) 4) (mul left.asI left.asI))
        ((n+2*i+1)*(n+2*i+2))) := by
  simp only [weightStep,R.mul_eq,R.over_eq,R.add_eq,OrbitPanel.ratio_eq,Nat.cast_ofNat]

theorem cell_weight_exact (n j : ℕ) (u : R) :
    (cellWeight n j u).asI = cellWeightBox n (rat (j+1) mesh) (rat j mesh) u.asI := by
  let base := baseMode n
  let t := ratio (j+1) mesh
  let l := ratio j mesh
  let w := weightBase base t u
  let step (i : ℕ) (a : I) := mul a
    (overNat (add (rat (↑((base+2*i)*(base+2*i)):ℤ) 4) (mul l.asI l.asI))
      ((base+2*i+1)*(base+2*i+2)))
  have P (m : ℕ) : (iter m w (weightStep base l)).asI = sweep m w.asI step := by
    induction m with
    | zero => rw [OrbitPanel.iter_zero,sweep_zero]
    | succ m ih => rw [OrbitPanel.iter_succ,sweep_succ,weight_step_eq,ih]
  have E := P ((n-base)/2)
  rw [cellWeight]
  refine E.trans ?_
  simp only [w,t,l,step,base_weight_eq,OrbitPanel.ratio_eq,Nat.cast_add,Nat.cast_one]
  rfl

structure WeightOK (u : ℕ → ℕ) : Prop where
  good : ∀ n < 8, ∀ cells ≤ 768, (modeWeights n cells).all pos=true ∧
    (modeWeights n cells).map lowerPt=row (fun j => point (getWeight u n j)) cells

theorem weight_literal {d : Decays} {u : ℕ → ℕ} (h : d.test=true)
    (H : Table.Valid ℕ (weightTest d) 0 96 u) : WeightOK u := by
  constructor
  intro n hn cells hc
  have S : (modeWeights n cells).size=cells := Array.size_ofFn
  have P (j : ℕ) (hj : j < cells) :
      pos (modeWeights n cells)[j]! = true ∧ lowerPt (modeWeights n cells)[j]! = point (getWeight u n j) := by
    let i := 12*n+j/64
    have V := H i (Nat.zero_le _) (by unfold i; omega)
    rw [weightTest] at V
    have K := test_all V (j%64) (by omega)
    rw [show Nat.div i 12=n by change i/12=_; unfold i; omega,
      show Nat.mod i 12=j/64 by change i%12=_; unfold i; omega,
      show Nat.add (Nat.mul 64 (j/64)) (j%64)=j from Nat.div_add_mod j 64] at K
    let x := rawWeight d n j
    have M : (modeWeights n cells)[j]! = x.asI := by
      simp only [modeWeights,get_ofFn _ hj,decay_literal h hc,
        row_get _ (show j+1<cells+1 by omega),rawWeight,x,cell_weight_exact,Nat.cast_add,Nat.cast_one]
    rw [M]
    change (x.good && (Z.pos 0).lt x.l && x.l.same (Z.pos (getWeight u n j)))=true at K
    simp only [Bool.and_eq_true,R.good_eq,Z.lt_true,Z.same_iff,Z.val_pos,Nat.cast_zero] at K
    have E : x.asI.lo = getWeight u n j := K.2
    exact ⟨Bool.and_eq_true_iff.mpr ⟨K.1.1,decide_eq_true K.1.2⟩,
      by simp only [lowerPt,K.1.1,if_true,E,point]⟩
  refine ⟨all_at (fun j hj => (P j (hj.trans_eq S)).1),?_⟩
  refine arr_eq (Array.size_map.trans (S.trans (row_size _ _).symm)) ?_
  intro j hj
  rw [Array.size_map] at hj
  rw [get_map _ hj,row_get _ (hj.trans_eq S)]
  exact (P j (hj.trans_eq S)).2

end TrackGrams
