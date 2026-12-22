module
public import TrackGrams.Exponential
import all TrackGrams.Exponential
@[expose] public section


namespace TrackGrams
open SPA SPA.Global SPA.Global.Reference SPA.ThreeBox
set_option maxHeartbeats 600000
set_option maxRecDepth 8192

def ScalarGuard (r : Frame) :=
  pos r.tau=true ∧ below r.tau r.sigma=true ∧ pos r.rate=true

theorem min_point (y : ℤ) : minI zero (point y) = point (-(gap y:ℤ)) := by
  have E : min zero.lo y = -(gap y:ℤ) := by
    change min (0:ℤ) y = -(↑(-y).toNat:ℤ)
    omega
  simp only [minI,within_zero.1,point_ok,Bool.true_and,if_true]
  exact ibox_eq E E

theorem negative_mul {r : Frame} (h : ScalarGuard r) (g : ℕ) :
    mul r.rate (point (-(g:ℤ))) =
      ⟨-(upMul r.rHi g:ℤ),-(downMul r.rLo g:ℤ)⟩ := by
  have R := positiveI h.2.2
  rw [upMul_eq,downMul_eq]
  simp only [mul,R.valid,point_ok,Bool.true_and,Bool.not_true,Bool.false_eq_true,if_false,
    ge_iff_le,R.nonneg,if_true]
  simp only [point,ceilDiv,Frame.rate]
  by_cases z : g=0
  · subst g
    simp
  have Z : ¬ (0:ℤ) ≤ -(g:ℤ) := by omega
  have U : -(g:ℤ) ≤ 0 := by omega
  simp only [if_neg Z,if_pos U,mul_neg,neg_neg]

def psi (r : Frame) (y : ℤ) := expNeg (mul r.rate (minI zero (point y)))

theorem psi_correct {r : Frame} (h : ScalarGuard r) (y : ℤ) :
    ExpOK (psi r y) (rawPsi r (gap y)) := by
  rw [psi,min_point]
  have E := negative_mul h (gap y)
  exact exp_correct (ok_mul (positiveI h.2.2).valid (point_ok _)) (congrArg I.hi E) (congrArg I.lo E)

def damp (r : Frame) (y : ℤ) :=
  transformedDamping r.sigma r.tau r.rate (point y)

structure DampOK (s : I) (x : ℕ) : Prop where
  nn : NonnegI s
  exactHi : s.hi=x

theorem DampOK.pt {s : I} {x : ℕ} (h : DampOK s x) : upperPt s = point x := by
  simp only [upperPt,h.nn.valid,if_true,h.exactHi,point]

theorem sub_cast {a b : ℕ} (h : (0:ℤ) ≤ (a:ℤ)-b) :
    (a:ℤ)-b = (Nat.sub a b:ℤ) := (Int.natCast_sub (by omega : b≤a)).symm

theorem damp_correct {r : Frame} (h : ScalarGuard r) (y : ℤ) :
    DampOK (damp r y) (rawDamp r (gap y)) := by
  have E := psi_correct h y
  obtain ⟨p,q,_⟩ := h
  have T := positiveI p
  simp only [below,Bool.and_eq_true,decide_eq_true_eq] at q
  have S := q.1.2
  have F : r.sigma.lo ≤ r.sigma.hi := of_decide_eq_true S
  have G := q.2
  have L := T.ordered
  have U : NonnegI (sub r.sigma r.tau) := by
    refine ⟨ok_sub S T.valid,?_⟩
    rw [sub_eq S T.valid]
    exact sub_nonneg.mpr G.le
  have V : (sub r.sigma r.tau).hi = (Nat.sub r.sHi r.tLo:ℤ) := by
    rw [sub_eq S T.valid]
    exact sub_cast (sub_nonneg.mpr (L.trans (G.le.trans F)))
  have B := T.prod E.nn
  have W := T.high_mul E.nn (show r.tau.hi=r.tHi from rfl) E.exactHi
  have A := T.mul_bound E.nn E.cap
  have J : 0 < (sub r.sigma (mul r.tau (psi r y))).lo := by
    rw [sub_eq S B.valid]
    exact sub_pos.mpr (A.trans_lt G)
  have D : NonnegI (sub r.sigma (mul r.tau (psi r y))) := ⟨ok_sub S B.valid,J.le⟩
  have K : (sub r.sigma (mul r.tau (psi r y))).lo =
      (Nat.sub r.sLo (upMul r.tHi (rawPsi r (gap y))):ℤ) := by
    rw [sub_eq S B.valid]
    dsimp only
    have X := (A.trans G.le)
    rw [W] at X ⊢
    exact sub_cast (sub_nonneg.mpr X)
  exact ⟨(U.prod E.nn).prod (D.inv J),
    (U.prod E.nn).high_mul (D.inv J) (U.high_mul E.nn V E.exactHi) (D.high_inv J K)⟩

end TrackGrams
