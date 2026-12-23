module
public import TrackOrbitPanel.Range
import all TrackOrbitPanel.Range
@[expose] public section


/-! Digit lookup and exact kernel-friendly evaluation of the coarse exponential. -/
namespace OrbitPanel
open SPA SPA.Global

set_option maxHeartbeats 600000
set_option maxRecDepth 8192

def G : ℕ := 1152921504606846976
def md (x y : ℕ) := Nat.shiftRight (Nat.mul x y) 60
def mu (x y : ℕ) := up (Nat.mul x y) 60

theorem cast_G : (G:ℤ)=gridOne := by decide
theorem cast_md (x y : ℕ) : (md x y:ℤ)=downProduct x y := by
  change ((↑((x*y) >>> 60)):ℤ) = _
  rw [Int.natCast_shiftRight,Int.natCast_mul]
  rfl
theorem cast_mu (x y : ℕ) : (mu x y:ℤ)=upProduct x y := by
  change ((↑(up (x*y) 60)):ℤ) = _
  rw [cast_up,Int.natCast_mul]
  rfl

structure Digits where
  lo : ℕ → ℕ
  hi : ℕ → ℕ

namespace Digits

def Exact (e : Digits) := ∀ t<5, ∀ j<256,
    ((lane 64 (e.lo t) j:ℤ) = (expTables[t]!)[j]!.lo ∧
     (lane 64 (e.hi t) j:ℤ) = (expTables[t]!)[j]!.hi)

def idx (a t : ℕ) := Nat.land (Nat.shiftRight a (Nat.sub 60 (Nat.mul 8 t))) 255
def rest (a : ℕ) := Nat.land a 268435455
def prodLo (e : Digits) (a n : ℕ) :=
  iter n G fun t v => md v (lane 64 (e.lo t) (idx a t))
def prodHi (e : Digits) (a n : ℕ) :=
  iter n G fun t v => mu v (lane 64 (e.hi t) (idx a t))

def lowAt (e : Digits) (a : ℕ) :=
  bif Nat.ble 73786976294838206464 a then 0
  else md (e.prodLo a 5) (Nat.sub G (rest a))

def highAt (e : Digits) (a : ℕ) :=
  bif Nat.ble 73786976294838206464 a then 1
  else low G (mu (e.prodHi a 5) (Nat.sub 1152921504606846977 (rest a)))

def damp (e : Digits) (v : R) : R := R.positive (e.lowAt v.l.debt) (e.highAt v.h.debt)

theorem idx_eq (a t : ℕ) : idx a t=Grid.digit a t := by exact Eq.refl _
theorem idx_lt (a t : ℕ) : idx a t<256 := by
  rw [idx_eq,Grid.digit_eq]
  exact Nat.mod_lt _ (by decide)
theorem rest_eq (a : ℕ) : (rest a:ℤ)=Grid.restBits a := by exact Eq.refl _
theorem rest_le (a : ℕ) : rest a ≤ G := by
  have t := Grid.rest_eq a
  rw [←rest_eq] at t
  have h := Nat.mod_lt a (by decide : 0<2^28)
  unfold G
  omega

variable {e : Digits}

theorem prodLo_next (e : Digits) (a n : ℕ) :
    e.prodLo a (n+1)=md (e.prodLo a n) (lane 64 (e.lo n) (idx a n)) :=
  iter_succ n G (fun t v => md v (lane 64 (e.lo t) (idx a t)))
theorem prodHi_next (e : Digits) (a n : ℕ) :
    e.prodHi a (n+1)=mu (e.prodHi a n) (lane 64 (e.hi n) (idx a n)) :=
  iter_succ n G (fun t v => mu v (lane 64 (e.hi t) (idx a t)))

theorem products (h : e.Exact) (a n : ℕ) (hn : n≤5) :
    (⟨e.prodLo a n,e.prodHi a n⟩ : Grid)=Grid.digitProduct a n := by
  induction n with
  | zero =>
    rw [Grid.digitProduct,prodLo,prodHi,iter_zero,iter_zero]
    rw [cast_G]
  | succ n ih =>
    have old := ih (by omega)
    obtain ⟨p,q⟩ := h n hn (idx a n) (idx_lt _ _)
    rw [prodLo_next,prodHi_next,cast_md,cast_mu,p,q,idx_eq,Grid.digitProduct,←old]

theorem exp (h : e.Exact) (x : Z) :
    (e.lowAt x.debt:ℤ)=(gridExpPoint x.val).lo ∧ (e.highAt x.debt:ℤ)=(gridExpPoint x.val).hi := by
  let a := x.debt
  have da : (-min x.val 0).toNat = a := by rw [min_comm]; unfold a; rw [Z.debt_eq]; omega
  have ge : (Nat.ble 73786976294838206464 a=true) = (a ≥ 64*gridOne.toNat) := by
    rw [Nat.ble_eq]
    rfl
  change (e.lowAt a:ℤ)=_ ∧ (e.highAt a:ℤ)=_
  rw [Grid.exp_repr,da]
  simp only [lowAt,highAt,Bool.cond_eq_ite,ge]
  split
  · simp
  · have l : (↑(Nat.sub G (rest a)):ℤ) = gridOne-Grid.restBits a := by
      exact (Int.ofNat_sub (rest_le a)).trans (by rw [cast_G,rest_eq])
    have u : (↑(Nat.sub 1152921504606846977 (rest a)):ℤ) = gridOne-Grid.restBits a+1 := by
      change ((↑(G+1-rest a:ℕ)):ℤ)=_
      rw [Int.ofNat_sub ((rest_le a).trans (Nat.le_succ G)),Nat.cast_succ,
        cast_G,rest_eq]
      omega
    have lo := congrArg Grid.lo (products h a 5 le_rfl)
    have hi := congrArg Grid.hi (products h a 5 le_rfl)
    change (↑(e.prodLo a 5):ℤ)=_ at lo
    change (↑(e.prodHi a 5):ℤ)=_ at hi
    have H := cast_md (e.prodLo a 5) (Nat.sub G (rest a))
    rw [lo,l] at H
    constructor
    · exact H.trans (max_eq_right (H ▸ Int.natCast_nonneg _)).symm
    · rw [low_eq,Nat.cast_min,cast_mu,hi,u,cast_G]

theorem damp_eq (h : e.Exact) (v : R) : (e.damp v).asG=gridDamp v.asG := by
  simp only [damp,R.positive,R.asG,Z.val_pos,gridDamp,(exp h v.l).1,(exp h v.h).2]

end Digits
end OrbitPanel




