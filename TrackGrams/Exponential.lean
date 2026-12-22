module
public import TrackGrams.Taylor
import all TrackGrams.Taylor
@[expose] public section


namespace TrackGrams
open SPA SPA.Global SPA.Global.Reference SPA.ThreeBox
set_option maxHeartbeats 70000
set_option maxRecDepth 8192

def expFinish (x : I) (v : ReduceState) : I :=
  if v.snd.hi > unit/32 then invalid else
  let s := squareLoop (recipPos (add (termLoop v.snd).fst ⟨0,1⟩)) v.fst
  if !ok s then invalid else
  if x.lo < -(bits:ℤ)*unit then ⟨0,s.hi⟩ else s

theorem exp_form (x : I) :
    expNeg x =
    if !ok x || x.hi>0 then invalid else
    if x.hi ≤ -(bits:ℤ)*unit then ⟨0,1⟩ else
    expFinish x (reductionLoop ⟨-x.hi,min (-x.lo) ((bits:ℤ)*unit)⟩) := by
  rfl


theorem finish_correct (x : I) (v : Reduction)
    (h : NonnegI v.state.snd) (p : v.state.snd.hi ≤ unit/32) :
    ExpOK (expFinish x v.state) (upSquares (upInv (taylor v.lo 56).total) v.count) := by
  let s := squareLoop (recipPos (add (termLoop v.state.snd).fst ⟨0,1⟩)) v.state.fst
  have K : ExpOK s (upSquares (upInv (taylor v.lo 56).total) v.count) :=
    square_result (term_recip h (show v.state.snd.lo=v.lo from rfl)) _
  have E : ok s=true := K.nn.valid
  unfold expFinish
  rw [if_neg (not_lt.mpr p)]
  change ExpOK (if !ok s then invalid else if x.lo < -(bits:ℤ)*unit then ⟨0,s.hi⟩ else s) _
  rw [E]
  simp only [Bool.not_true,Bool.false_eq_true,if_false]
  split
  · have H : ok (⟨0,s.hi⟩ : I)=true := decide_eq_true K.nn.upper
    exact ⟨⟨H,le_rfl⟩,K.cap,K.exactHi⟩
  exact K

theorem exp_correct {x : I} (h : ok x=true) {a b : ℕ}
    (H : x.hi = -(a:ℤ)) (L : x.lo = -(b:ℤ)) :
    ExpOK (expNeg x) (rawExp a b) := by
  have F : ¬ x.hi>0 := by omega
  have A : x.lo ≤ x.hi := of_decide_eq_true h
  have C : x.hi ≤ -(bits:ℤ)*unit ↔ maxArg ≤ a := by
    rw [H,neg_mul,neg_le_neg_iff,←maxArg_eq]
    omega
  rw [exp_form,rawExp]
  simp only [h,Bool.not_true,Bool.false_or,decide_eq_true_eq,if_neg F]
  by_cases z : maxArg ≤ a
  · rw [if_pos (C.mpr z),Nat.ble_eq.mpr z]
    exact ⟨⟨by decide,by decide⟩,by decide,rfl⟩
  rw [if_neg (mt C.mp z),show Nat.ble maxArg a=false from Bool.eq_false_iff.mpr
    (fun t => z (Nat.ble_eq.mp t))]
  rw [show Nat.min b maxArg=min b maxArg from rfl,cond_false]
  rw [H,L,neg_neg,neg_neg,←maxArg_eq]
  have R := reduction_result a b (by omega) (by omega)
  rw [R.1]
  exact finish_correct x (reduceArg ⟨a,min b maxArg,0⟩ 20) R.2.1 R.2.2

end TrackGrams
