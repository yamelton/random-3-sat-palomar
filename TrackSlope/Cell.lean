module
public import TrackSlope.Index
import all TrackSlope.Index
@[expose] public section


/-! Straight-line scalar cost and transpose contribution. The signed
quantities are represented as differences of natural numbers. -/
namespace TrackSlope
open ThreeSat ThreeSat.Enclosure TrackStability
set_option maxHeartbeats 1500000
set_option maxRecDepth 8192
set_option exponentiation.threshold 512

def delta (i : ℕ) (u : Up) : Z := ⟨u.hi+offset*2^82,2^96+i*2^82⟩
def error (i v zp zn : ℕ) : Z := ⟨zp*2^53+v*offset,zn*2^53+v*i⟩
def changeAt (u : Up) : Z := ⟨u.hi,2^96⟩

def penalty (x : Fixed) (u : Up) (v c : ℕ) :=
  v*((x.hi*u.err+x.err*c)*2^46+x.hi*c*x.e)+2^277

def finish (x : Fixed) (u : Up) (v zp zn i q : ℕ) : Cell :=
  let c := changeAt u
  let e := error i v zp zn
  let m := v*x.hi
  let a := c.smul m
  let w := e.smul (q*2^161)
  let B := penalty x u v c.mag
  let r := (a.add (w.smul 2)).byNat (2^231)
  let total := ((delta i u).smul (m*v*16384)).add ((a.add w).mul e)
  ⟨q,r.p,r.n,total.p,total.n,r.mag^2,B^2,e.mag^2⟩

def evaluate (E : ℕ → Up) (G : ℕ → ℕ) (x : Fixed) (y : Roof) (v zp zn : ℕ) (cut : Bool) :=
  let i := idx x.u y.g v zp zn cut
  finish x (E i) v zp zn i (price G x.u y.g y.hi i)

private theorem delta_eq (i : ℕ) (u : Up) :
    (delta i u).val = (changeAt u).val - phase i*(Slope.Z/Slope.P) := by
  simp only [delta,changeAt,phase,Z.val,Int.natCast_add,Int.natCast_mul,Int.natCast_pow,
    Nat.cast_ofNat,show Slope.Z/Slope.P = 2^82 by decide +kernel]
  ring

private theorem error_eq (i v zp zn : ℕ) :
    (error i v zp zn).val = ((zp:ℤ)-zn)*(Slope.E0/Radar.S) - v*phase i := by
  simp only [error,phase,Z.val,Int.natCast_add,Int.natCast_mul,Int.natCast_pow,
    Nat.cast_ofNat,show Slope.E0/Radar.S = 2^53 by decide +kernel]
  ring

private theorem penalty_eq (x : Fixed) (u : Up) (v : ℕ) :
    (penalty x u v (changeAt u).mag:ℤ) =
    (v:ℤ)*(((x.hi:ℤ)*u.err+x.err*mag (changeAt u).val)*Tint.R+
      mag ((x.hi:ℤ)*(changeAt u).val)*x.e)+Slope.B0/Radar.S := by
  simp only [penalty,Int.natCast_add,Int.natCast_mul,Int.natCast_pow,Nat.cast_ofNat,
    Z.val_mag,show Slope.B0/Radar.S = 2^277 by decide +kernel,show Tint.R = 2^46 by decide +kernel,
    show ∀ z, mag z = |z| from fun _ => abs_eq_max_neg.symm,
    abs_mul,abs_of_nonneg (Int.natCast_nonneg x.hi)]

private theorem at_index {E G} (t : Tables E G) (i : ℕ) (hi : i ≤ 851968) :
    Radar.get table.exp (phase i + Slope.maxP).toNat = (E i).val := by
  rw [show (phase i + Slope.maxP).toNat = i by
    change ((i:ℤ)-425984+425984).toNat = i
    omega]
  exact t.exp i hi

theorem finish_eq {E G} (t : Tables E G) (x : Fixed) (y : Roof) (hx : x.u ≤ anchor)
    (v zp zn i : ℕ) (hi : i ≤ 851968) :
    (finish x (E i) v zp zn i (price G x.u y.g y.hi i)).Correct
      (Slope.quad table x.val y.val v ((zp:ℤ)-zn) (phase i)) := by
  let u := E i
  let q := price G x.u y.g y.hi i
  let c := changeAt u
  let e := error i v zp zn
  let a := c.smul (v*x.hi)
  let w := e.smul (q*2^161)
  let r := (a.add (w.smul 2)).byNat (2^231)
  let b := penalty x u v c.mag
  let h := ((delta i u).smul (v*x.hi*v*16384)).add ((a.add w).mul e)
  have hc : (u.hi:ℤ)-Slope.Z = c.val := by
    simp only [c,changeAt,Z.val,Int.natCast_pow,Nat.cast_ofNat,Slope.Z]
  have ha : (v:ℤ)*((x.hi:ℤ)*c.val) = a.val := by
    simp only [a,Z.val_smul,Int.natCast_mul]
    ring
  have hw : (q:ℤ)*e.val*(Slope.A0/(2*Slope.unit*Slope.E0)) = w.val := by
    simp only [w,Z.val_smul,Int.natCast_mul,Int.natCast_pow,Nat.cast_ofNat,
      show Slope.A0/(2*Slope.unit*Slope.E0) = 2^161 by decide +kernel]
    ring
  have hr : (a.val+2*w.val)/(Slope.A0/Radar.S) = r.val := by
    simp only [r,Z.val_byNat,Z.val_add,Z.val_smul,Int.natCast_pow,Nat.cast_ofNat,
      show Slope.A0/Radar.S = 2^231 by decide +kernel,mul_comm w.val]
  have hh : (v:ℤ)*v*x.hi*(c.val-phase i*(Slope.Z/Slope.P))*Slope.P +
      (a.val+w.val)*e.val = h.val := by
    simp only [h,Z.val_add,Z.val_mul,Z.val_smul,Int.natCast_mul,Nat.cast_ofNat,delta_eq,
      show Slope.P = 16384 by decide +kernel,c]
    ring
  simp only [Slope.quad,at_index t i hi,price_eq t x y i hx,← error_eq]
  change Cell.Correct ⟨q,r.p,r.n,h.p,h.n,r.mag^2,b^2,e.mag^2⟩
    ⟨q,((v:ℤ)*((x.hi:ℤ)*((u.hi:ℤ)-Slope.Z))+2*((q:ℤ)*e.val*
      (Slope.A0/(2*Slope.unit*Slope.E0))))/(Slope.A0/Radar.S),
    (v:ℤ)*(((x.hi:ℤ)*u.err+x.err*mag ((u.hi:ℤ)-Slope.Z))*Tint.R+
      mag ((x.hi:ℤ)*((u.hi:ℤ)-Slope.Z))*x.e)+Slope.B0/Radar.S,
    (v:ℤ)*v*x.hi*((u.hi:ℤ)-Slope.Z-phase i*(Slope.Z/Slope.P))*Slope.P +
      ((v:ℤ)*((x.hi:ℤ)*((u.hi:ℤ)-Slope.Z))+(q:ℤ)*e.val*
        (Slope.A0/(2*Slope.unit*Slope.E0)))*e.val,e.val⟩
  rw [hc,ha,hw,hr,hh,← penalty_eq]
  exact ⟨rfl,rfl,rfl,by simp only [Int.natCast_pow,Z.val_mag,sq_abs],
    by simp only [Int.natCast_pow,b,c],by simp only [Int.natCast_pow,Z.val_mag,sq_abs]⟩

theorem evaluate_eq {E G} (t : Tables E G) (x : Fixed) (y : Roof) (hx : x.u ≤ anchor)
    (v zp zn : ℕ) (hv : 0 < v) (cut : Bool) :
    (evaluate E G x y v zp zn cut).Correct
      (Slope.quad table x.val y.val v ((zp:ℤ)-zn)
        (Slope.choose x.val y.val v ((zp:ℤ)-zn) cut)) := by
  rw [idx_eq _ _ _ _ _ hv]
  exact finish_eq t x y hx v zp zn _ (idx_bound hx _ _ _ _ _)

end TrackSlope
