module
public import TrackSlope.Fast
import all TrackSlope.Fast
@[expose] public section


/-! A fused form of the slope arithmetic. The cap depending on `cut` is
shared by every column of a row. The objective uses the square of the
residual already needed for the sum of squares. -/
namespace TrackSlope
open ThreeSat TrackStability
set_option maxHeartbeats 1500000
set_option maxRecDepth 8192
set_option exponentiation.threshold 512

def quickIndex (lim v zp zn : ℕ) (cut : Bool) :=
  let step := (zp*2^53+v*offset+v/2-zn*2^53)/v
  lower lim (lower (cond cut 360448 851968) step)

def quickPrice (G : ℕ → ℕ) (lim eg i : ℕ) :=
  lower 65536 (eg*G ((lim-i)/16)/2^176 + 1)

def quickTotal (a e : Z) (v zp zn q : ℕ) : Z :=
  let k := v*16384
  ⟨a.p*(k+e.p)+a.n*(zn*2^53)+q*2^161*e.mag^2,
   a.p*e.n+a.n*(k+zp*2^53)⟩

def quickFinish (x : Fixed) (u : Up) (v zp zn i q : ℕ) : Cell :=
  let c := changeAt u
  let e := error i v zp zn
  let a := c.smul (v*x.hi)
  let r := (a.add (e.smul (q*2^162))).byNat (2^231)
  let b := penalty x u v c.mag
  let t := quickTotal a e v zp zn q
  ⟨q,r.p,r.n,t.p,t.n,(r.p+r.n)^2,b^2,e.mag^2⟩

def evalQuick (E : ℕ → Up) (G : ℕ → ℕ) (x : Fixed) (y : Roof) (v zp zn : ℕ) (cut : Bool) :=
  let lim := (x.u + anchor - y.g)/2^32
  let i := quickIndex lim v zp zn cut
  quickFinish x (E i) v zp zn i (quickPrice G lim y.hi i)

private theorem clamp_eq (lim step : ℕ) (hl : lim ≤ 851968) (cut : Bool) :
    lower lim (lower (cond cut 360448 851968) step) =
      lower lim (cond cut (lower 360448 step) step) := by
  cases cut
  · simp only [cond_false,lower_eq,← min_assoc,min_eq_left hl]
  · rfl

private theorem quickIndex_eq (x : Fixed) (y : Roof) (hx : x.u ≤ anchor)
    (v zp zn : ℕ) (cut : Bool) :
    quickIndex ((x.u+anchor-y.g)/2^32) v zp zn cut = idx x.u y.g v zp zn cut := by
  have hl : (x.u+anchor-y.g)/2^32 ≤ 851968 := by unfold anchor at *; omega
  unfold quickIndex idx step
  rw [show zp*2^53+v*offset+v/2 = zp*2^53+v/2+offset*v by ring]
  exact clamp_eq _ _ hl cut

private theorem quickPrice_eq (G : ℕ → ℕ) (x : Fixed) (y : Roof) (i : ℕ) :
    quickPrice G ((x.u+anchor-y.g)/2^32) y.hi i = price G x.u y.g y.hi i := by
  have h : ((x.u+anchor-y.g)/2^32-i)/16 = curve x.u y.g i := by
    unfold curve
    omega
  rw [quickPrice,price,h]

private theorem alpha_eq (e : Z) (q : ℕ) :
    e.smul (q*2^162) = (e.smul (q*2^161)).smul 2 := by
  simp only [Z.smul,mul_assoc]
  rfl

private theorem alpha_mag (x : Z) :
    (x.byNat (2^231)).p + (x.byNat (2^231)).n = (x.byNat (2^231)).mag := by
  unfold Z.byNat Z.mag
  dsimp only
  omega

private theorem total_eq (x : Fixed) (u : Up) (v zp zn i q : ℕ) :
    let a := (changeAt u).smul (v*x.hi)
    let e := error i v zp zn
    let w := e.smul (q*2^161)
    (quickTotal a e v zp zn q).val =
      (((delta i u).smul (v*x.hi*v*16384)).add ((a.add w).mul e)).val := by
  simp only [Z.val_add,Z.val_mul,Z.val_smul]
  simp only [quickTotal,Z.val,Int.natCast_add,
    Int.natCast_mul,Int.natCast_pow,Nat.cast_ofNat,Z.val_mag,sq_abs]
  simp only [Z.smul,changeAt,error,delta,Int.natCast_add,Int.natCast_mul,Int.natCast_pow,
    Nat.cast_ofNat]
  ring

private theorem finish_correct (x : Fixed) (u : Up) (v zp zn i q : ℕ) {z : Slope.Cell}
    (h : (finish x u v zp zn i q).Correct z) :
    (quickFinish x u v zp zn i q).Correct z := by
  unfold quickFinish
  simp only [alpha_eq,alpha_mag]
  refine ⟨h.q,h.a,?_,h.a2,h.b2,h.e2⟩
  exact h.v.trans (total_eq x u v zp zn i q).symm

theorem evalQuick_eq {E G} (t : Tables E G) (x : Fixed) (y : Roof) (hx : x.u ≤ anchor)
    (v zp zn : ℕ) (hv : 0 < v) (cut : Bool) :
    (evalQuick E G x y v zp zn cut).Correct
      (Slope.quad table x.val y.val v ((zp:ℤ)-zn)
        (Slope.choose x.val y.val v ((zp:ℤ)-zn) cut)) := by
  unfold evalQuick
  simp only [quickIndex_eq x y hx, quickPrice_eq]
  exact finish_correct _ _ _ _ _ _ _ (evaluate_eq t x y hx v zp zn hv cut)

noncomputable def quickExp (i : ℕ) : Up := ⟨(exp i).hi,1+(1-Nat.xor i offset)⟩

private theorem err_eq (i : ℕ) :
    1+(1-Nat.xor i offset) = expErr (i/1024*1024+i%1024) := by
  rw [Nat.div_add_mod']
  change 1+(1-(i ^^^ offset)) = 1+(1-(i-offset+(offset-i)))
  by_cases h : i = offset
  · subst i; simp
  · have hh : i ^^^ offset ≠ 0 := by
      intro he
      apply h
      simpa [Nat.xor_assoc] using congrArg (fun x : ℕ => x ^^^ offset) he
    omega

theorem quickExp_eq : quickExp = exp := by
  funext i
  rw [quickExp,exp.correct,err_eq]
  rfl

#print axioms evalQuick_eq
#print axioms quickExp_eq
end TrackSlope
