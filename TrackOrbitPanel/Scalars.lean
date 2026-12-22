module
public import TrackOrbitPanel.Moments
import all TrackOrbitPanel.Moments
public import TrackGrams.Decay
import all TrackGrams.Decay
@[expose] public section


/-! Three scalar constants used to assemble the orbit matrices. -/
namespace OrbitPanel
open SPA SPA.Global SPA.ThreeBox
set_option maxHeartbeats 150000
set_option maxRecDepth 8192

def Z.same (x y : Z) := Nat.beq (Nat.add x.p y.n) (Nat.add y.p x.n)
theorem Z.same_iff (x y : Z) : x.same y=true ↔ x.val=y.val := by
  simp only [same,Nat.beq_eq,val]
  change x.p+y.n=y.p+x.n ↔ _
  omega

def R.same (x y : R) := x.l.same y.l && x.h.same y.h
theorem R.same_iff (x y : R) : x.same y=true ↔ x.asI=y.asI := by
  simp only [same,Bool.and_eq_true,Z.same_iff,asI,I.mk.injEq]

def R.divP (x y : R) := x.mul y.reciprocal
@[simp] theorem R.divP_eq (x y : R) : (x.divP y).asI=divPos x.asI y.asI := by
  rw [divP,mul_eq,reciprocal_eq,divPos]

def R.widen (x : R) :=
  bif x.good then (⟨x.l.subN 1,x.h.addN 1⟩ : R) else R.bad
@[simp] theorem R.widen_eq (x : R) : x.widen.asI=widenUnits x.asI 1 := by
  simp only [widen,Bool.cond_eq_ite,good_eq,widenUnits]
  split <;> simp [asI,bad,positive,invalid]

def angleTerms (x : R) (n : ℕ) : R × R :=
  let v := (x.mul x).neg
  iter n (x,R.zero) fun j a =>
    (a.1.mul v,a.2.add (a.1.over (Nat.add (Nat.mul 2 j) 1)))

private def angleBody (x : I) (j : ℕ) (s : MProd I I) : Id (ForInStep (MProd I I)) :=
  .yield ⟨mul s.1 (neg (mul x x)),add s.2 (overNat s.1 (2*j+1))⟩

private theorem angle_eq (x : R) (n : ℕ) :
    forIn (m:=Id) [:n] (⟨x.asI,zero⟩ : MProd I I) (angleBody x.asI) =
      ⟨(angleTerms x n).1.asI,(angleTerms x n).2.asI⟩ := by
  let a := fun k => (⟨(angleTerms x k).1.asI,(angleTerms x k).2.asI⟩ : MProd I I)
  have e : (⟨x.asI,zero⟩ : MProd I I)=a 0 := by simp [a,angleTerms,iter_zero]
  rw [e]
  refine advanceZero _ a _ ?_
  intro i _
  simp only [a,angleBody,angleTerms,iter_succ,R.add_eq,R.over_eq,R.mul_eq,R.neg_eq]
  rfl

def arctan (n : ℕ) := (angleTerms (ratio 1 n) 96).2.widen

theorem arctan_eq (n : ℕ) (h : 5≤n) : (arctan n).asI=atanInv n := by
  rw [arctan,R.widen_eq]
  have e := angle_eq (ratio 1 n) 96
  rw [ratio_eq,Nat.cast_one] at e
  unfold atanInv
  rw [if_neg (by omega : ¬ n < 5)]
  change _ = widenUnits (forIn (m:=Id) [:96] (⟨rat 1 n,zero⟩ : MProd I I)
    (angleBody (rat 1 n))).2 1
  rw [e]

def piApprox := ((arctan 5).scale 16).sub ((arctan 239).scale 4)

theorem piApprox_eq : piApprox.asI=pi := by
  rw [piApprox,R.sub_eq,R.scale_eq,R.scale_eq,arctan_eq _ le_rfl,arctan_eq _ (by decide),pi]

structure Scalars where
  angle : R
  base : R
  aliasing : R

def Scalars.test (q : Scalars) : Bool :=
  let decay := Exponential.fast (q.angle.scale 8).neg
  q.angle.same piApprox && q.base.same (Exponential.fast (q.angle.over 16).neg) &&
    q.aliasing.same (decay.divP (R.one.sub decay))

structure Scalars.Exact (q : Scalars) : Prop where
  angle : q.angle.asI=pi
  base : q.base.asI=TrackGrams.decayRoot
  aliasing : q.aliasing.asI=aliasFactor

theorem Scalars.checked {q : Scalars} (h : q.test=true) : q.Exact := by
  simp only [test,Bool.and_eq_true,R.same_iff,piApprox_eq] at h
  have e := h.1.1
  simp only [R.divP_eq,Exponential.fast_eq,R.neg_eq,R.over_eq,R.scale_eq,R.sub_eq,
    R.asI_one,e] at h
  exact ⟨e,h.1.2,h.2⟩

end OrbitPanel
