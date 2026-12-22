module
public import TrackSlope.Encoding
import all TrackSlope.Encoding
public import TrackPower.Ball
import all TrackPower.Ball
@[expose] public section


/-! Integer endpoint tests for Slope.up, plus exact ball operations for
its exponential and divided-difference tables. -/
namespace TrackSlope
open ThreeSat ThreeSat.Enclosure TrackStability TrackPower
set_option maxHeartbeats 1500000
set_option maxRecDepth 8192
set_option exponentiation.threshold 512

def first (x : B) := (x.c.p+x.e-x.c.n)/2^164+1
def last (x : B) := (x.c.p-(x.c.n+x.e))/2^164

def testUp (x : B) (u : Up) :=
  Nat.ble (x.c.n+x.e) x.c.p && Nat.beq (first x) u.hi && Nat.beq (last x+u.err) u.hi

def testTop (x : B) (v : ℕ) := Nat.ble x.c.n (x.c.p+x.e) && Nat.beq (first x) v

private theorem reduce (z : ℤ) : z*Slope.Z/D = z/2^164 := by
  rw [show D = 2^164*Slope.Z by decide +kernel]
  exact Int.mul_ediv_mul_of_pos_left _ _ (by decide +kernel)

theorem first_eq (x : B) (h : x.c.n ≤ x.c.p+x.e) :
    (Slope.up x.val).top = (first x:ℤ) := by
  simp only [Slope.up,reduce,first,Box.hi,B.val,Z.val,Int.natCast_add,Int.natCast_ediv,
    Int.natCast_sub h,Int.natCast_pow,Nat.cast_ofNat,Int.natCast_one]
  rw [show (x.c.p:ℤ)-x.c.n+x.e = x.c.p+(x.e:ℤ)-x.c.n by omega]

theorem up_eq {x : B} {u : Up} (h : testUp x u = true) : Slope.up x.val = u.val := by
  simp only [testUp,Bool.and_eq_true,Nat.ble_eq,Nat.beq_eq] at h
  have hu := first_eq x (by omega)
  have hl : x.val.lo*Slope.Z/D = (last x:ℤ) := by
    simp only [reduce,last,Box.lo,B.val,Z.val,Int.natCast_ediv,Int.natCast_sub h.1.1,
      Int.natCast_add,Int.natCast_pow,Nat.cast_ofNat]
    rw [sub_sub]
  have ht := congrArg (Int.ofNat) h.1.2
  change (first x:ℤ) = u.hi at ht
  rw [ht] at hu
  change Slope.Up.mk (Slope.up x.val).top ((Slope.up x.val).top-x.val.lo*Slope.Z/D) = _
  rw [hu,hl,show (u.hi:ℤ)-(last x:ℤ) = (u.err:ℤ) by omega]
  rfl

theorem top_eq {x : B} {v : ℕ} (h : testTop x v = true) : (Slope.up x.val).top = (v:ℤ) := by
  simp only [testTop,Bool.and_eq_true,Nat.ble_eq,Nat.beq_eq] at h
  rw [first_eq x h.1,h.2]

def expSmall (k : ℕ) := (B.rat (.pos k) 16384).evalExp
def expLarge (i : ℕ) := (B.rat ⟨i*1024,offset⟩ 16384).evalExp
def positive (n : ℕ) := (B.rat ⟨0,n⟩ (2^46)).evalExp

theorem expSmall_eq (k : ℕ) : (expSmall k).val = Slope.small k := by
  simp only [expSmall,B.val_evalExp,B.val_rat,Z.val_pos,Slope.small]
  rfl

theorem expLarge_eq (i : ℕ) : (expLarge i).val = Slope.large i := by
  simp only [expLarge,B.val_evalExp,B.val_rat,Z.val,Int.natCast_mul,Nat.cast_ofNat,Slope.large]
  rfl

theorem positive_eq (n : ℕ) : (positive n).val = (Box.rat (-(n:ℤ)) Tint.R).evalExp := by
  simp only [positive,B.val_evalExp,B.val_rat,Z.val,Int.natCast_zero,zero_sub,
    Int.natCast_pow,Nat.cast_ofNat,Tint.R]

private theorem exp_nonneg (v : Box) : 0 ≤ v.evalExp.mid := by
  let x := (((v.div (2^26)).series 20).2.grow 1).square 25
  change 0 ≤ x.mid*x.mid/D
  exact Int.ediv_nonneg (mul_self_nonneg _) (by decide +kernel)

theorem positive_top (n : ℕ) :
    (Slope.positive (-(n:ℤ))).top = (first (positive n):ℤ) := by
  rw [Slope.positive,← positive_eq]
  have hh : 0 ≤ (positive n).val.mid := by rw [positive_eq]; exact exp_nonneg _
  simp only [B.val,Z.val] at hh
  exact first_eq _ (by omega)

def reciprocal (x : B) :=
  let a := lowerDen x
  let b := upperDen x
  let l := d^2/b
  let h := d^2/a+1
  B.mk (.pos ((l+h)/2)) ((h-l)/2+1)
where
  lowerDen (x : B) := max 1 (x.c.p-(x.c.n+x.e))
  upperDen (x : B) := max 1 (x.c.p+x.e-x.c.n)

theorem reciprocal_eq (x : B) : (reciprocal x).val = x.val.recip := by
  have hl : (reciprocal.lowerDen x:ℤ) = max 1 x.val.lo := by
    simp only [reciprocal.lowerDen,B.val,Box.lo,Z.val]
    omega
  have hu : (reciprocal.upperDen x:ℤ) = max 1 x.val.hi := by
    simp only [reciprocal.upperDen,B.val,Box.hi,Z.val]
    omega
  have hh : d^2/reciprocal.upperDen x ≤ d^2/reciprocal.lowerDen x + 1 := by
    apply Nat.le_succ_of_le
    exact Nat.div_le_div_left (by unfold reciprocal.lowerDen reciprocal.upperDen; omega)
      (by unfold reciprocal.lowerDen; omega)
  simp only [reciprocal,B.val,Z.val_pos,Int.natCast_add,Int.natCast_ediv,Int.natCast_sub hh,
    Int.natCast_pow,cast_d,Nat.cast_ofNat,Int.natCast_one,hl,hu,Box.recip,Box.tie]

def gammaB (k : ℕ) :=
  let x := B.rat (.pos k) 1024
  let y := (B.one.sub ((B.one.add x).mul x.neg.evalExp)).scale 2
  y.mul (reciprocal (x.mul x))

def checkGamma (k g : ℕ) :=
  if k = 0 then Nat.beq g (2^96) else testTop (gammaB k) g

theorem gamma_eq {k g : ℕ} (h : checkGamma k g = true) : Slope.gamma k = (g:ℤ) := by
  unfold checkGamma at h
  by_cases hk : k = 0
  · rw [if_pos hk,Nat.beq_eq] at h
    rw [Slope.gamma,if_pos hk,h]
    rfl
  · rw [if_neg hk] at h
    rw [Slope.gamma,if_neg hk]
    have he := top_eq h
    simp only [gammaB,B.val_mul,B.val_scale,B.val_sub,B.val_one,B.val_add,B.val_evalExp,
      B.val_neg,reciprocal_eq,B.val_rat,Z.val_pos,Nat.cast_ofNat] at he
    exact he

end TrackSlope
