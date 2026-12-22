module
public import TrackGrams.DotProof
import all TrackGrams.DotProof
@[expose] public section


namespace TrackGrams
open SPA SPA.Global SPA.Global.Reference SPA.ThreeBox
set_option maxHeartbeats 600000
set_option maxRecDepth 8192

theorem downMul_eq (x y : ℕ) :
    (downMul x y:ℤ) = (x:ℤ)*y/unit := by
  change (↑((x*y) >>> 384):ℤ) = _
  rw [Nat.shiftRight_eq_div_pow,Int.natCast_ediv,Nat.cast_mul]
  rfl

theorem upMul_eq (x y : ℕ) :
    (upMul x y:ℤ) = ceilDiv ((x:ℤ)*y) unit := by
  change (↑((x*y+(fineOne-1)) >>> 384):ℤ) = _
  rw [Nat.shiftRight_eq_div_pow,Int.natCast_ediv,Nat.cast_add,Nat.cast_mul,
    Int.natCast_sub (by decide : 1≤fineOne),fineOne_int,Nat.cast_one,ceil_eq _ unitP]
  rfl

theorem upInv_eq {x : ℕ} (h : 0 < x) :
    (upInv x:ℤ) = ceilDiv (unit^2) x := by
  change (↑((2^768+(x-1))/x:ℕ):ℤ) = _
  rw [Int.natCast_ediv,Nat.cast_add,Int.natCast_sub h,Nat.cast_one,
    ceil_eq _ (by omega : (0:ℤ) < x)]
  rfl

theorem ok_neg {a : I} (h : ok a=true) : ok (neg a)=true :=
  I.valid_of_contains (I.contains_neg (lower_ok h))

theorem ok_sub {a b : I} (h : ok a=true) (k : ok b=true) : ok (sub a b)=true :=
  ok_add h (ok_neg k)

theorem sub_eq {a b : I} (h : ok a=true) (k : ok b=true) :
    sub a b = ⟨a.lo-b.hi,a.hi-b.lo⟩ := by
  rw [sub,add_eq h (ok_neg k)]
  simp only [neg,sub_eq_add_neg]

theorem ok_over {a : I} (h : ok a=true) {d : ℕ} (k : 0 < d) :
    ok (overNat a d)=true :=
  I.valid_of_contains (I.contains_overNat (lower_ok h) k)

structure NonnegI (a : I) : Prop where
  valid : ok a=true
  nonneg : 0 ≤ a.lo

theorem one_nonneg : NonnegI one := ⟨by decide,by decide⟩

theorem NonnegI.ordered {a : I} (h : NonnegI a) : a.lo ≤ a.hi := of_decide_eq_true h.valid

theorem NonnegI.upper {a : I} (h : NonnegI a) : 0 ≤ a.hi := h.nonneg.trans h.ordered

theorem positiveI {x : I} (h : pos x=true) : NonnegI x :=
  ⟨(Bool.and_eq_true_iff.mp h).1,(of_decide_eq_true (Bool.and_eq_true_iff.mp h).2).le⟩

theorem NonnegI.sum {a b : I} (h : NonnegI a) (k : NonnegI b) : NonnegI (add a b) := by
  refine ⟨ok_add h.valid k.valid,?_⟩
  rw [add_eq h.valid k.valid]
  exact add_nonneg h.nonneg k.nonneg

theorem NonnegI.mul_eq {a b : I} (h : NonnegI a) (k : NonnegI b) :
    mul a b = ⟨a.lo*b.lo/unit,ceilDiv (a.hi*b.hi) unit⟩ := by
  simp [mul,h.valid,k.valid,h.nonneg,k.nonneg]

theorem NonnegI.prod {a b : I} (h : NonnegI a) (k : NonnegI b) : NonnegI (mul a b) := by
  refine ⟨ok_mul h.valid k.valid,?_⟩
  rw [h.mul_eq k]
  exact Int.ediv_nonneg (mul_nonneg h.nonneg k.nonneg) unitP.le

theorem NonnegI.over {a : I} (h : NonnegI a) {d : ℕ} (k : 0 < d) :
    NonnegI (overNat a d) := by
  refine ⟨ok_over h.valid k,?_⟩
  rw [over_eq h.valid k]
  exact Int.ediv_nonneg h.nonneg (by omega)

theorem NonnegI.inv {a : I} (h : NonnegI a) (k : 0 < a.lo) :
    NonnegI (recipPos a) := by
  refine ⟨ok_recip h.valid k,?_⟩
  simp only [recipPos,h.valid,decide_eq_true k,Bool.true_and,if_true]
  exact Int.ediv_nonneg (sq_nonneg _) h.upper

theorem NonnegI.low_mul {a b : I} (h : NonnegI a) (k : NonnegI b)
    {x y : ℕ} (X : a.lo=x) (Y : b.lo=y) : (mul a b).lo=(downMul x y:ℤ) := by
  rw [h.mul_eq k,downMul_eq,X,Y]

theorem NonnegI.high_mul {a b : I} (h : NonnegI a) (k : NonnegI b)
    {x y : ℕ} (X : a.hi=x) (Y : b.hi=y) : (mul a b).hi=(upMul x y:ℤ) := by
  rw [h.mul_eq k,upMul_eq,X,Y]

theorem NonnegI.high_inv {a : I} (h : NonnegI a) (k : 0 < a.lo)
    {x : ℕ} (X : a.lo=x) : (recipPos a).hi=(upInv x:ℤ) := by
  rw [upInv_eq (by omega)]
  simp only [recipPos,h.valid,decide_eq_true k,Bool.true_and,if_true]
  rw [X]

theorem NonnegI.mul_bound {a b : I} (h : NonnegI a) (k : NonnegI b)
    (U : b.hi≤unit) : (mul a b).hi ≤ a.hi := by
  rw [h.mul_eq k]
  exact upper_ceil unitP (mul_le_mul_of_nonneg_left U h.upper)

theorem NonnegI.inv_bound {a : I} (h : NonnegI a) (k : unit ≤ a.lo) :
    (recipPos a).hi ≤ unit := by
  have K := unitP.trans_le k
  simp only [recipPos,h.valid,decide_eq_true K,Bool.true_and,if_true]
  exact upper_ceil K (by rw [pow_two]; exact mul_le_mul_of_nonneg_left k unitP.le)

end TrackGrams
