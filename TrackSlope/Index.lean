module
public import TrackSlope.Encoding
import all TrackSlope.Encoding
@[expose] public section


/-! The centred exponential index and the divided-difference index.
Both clamp signed divisions using truncated natural subtraction. -/
namespace TrackSlope
open ThreeSat ThreeSat.Enclosure
set_option maxHeartbeats 1500000
set_option maxRecDepth 8192

/-- `step` carries an offset of 26·2^14 before rounding. -/
def step (v zp zn : ℕ) := (zp*2^53 + v/2 + offset*v - zn*2^53)/v

def idx (u g v zp zn : ℕ) (cut : Bool) :=
  let t := step v zp zn
  lower ((u+anchor-g)/2^32) (cond cut (lower 360448 t) t)

def phase (i : ℕ) := (i:ℤ)-(offset:ℤ)

def curve (u g i : ℕ) := (u+anchor-(g+i*2^32))/2^36

def price (G : ℕ → ℕ) (u g eg i : ℕ) := lower 65536 (eg*G (curve u g i)/2^176 + 1)

private theorem div_nat (a b d : ℕ) (hd : 0 < d) :
    (((a:ℤ)-(b:ℤ))/(d:ℤ)).toNat = (a-b)/d := by
  have hd' : (0:ℤ) < d := by exact_mod_cast hd
  rcases le_total b a with h|h
  · rw [← Int.natCast_sub h,← Int.natCast_ediv,Int.toNat_natCast]
  · have hs : ((a:ℤ)-b)/(d:ℤ) ≤ 0 := Int.ediv_nonpos_of_nonpos_of_neg (by omega) hd'
    rw [Int.toNat_of_nonpos hs,Nat.sub_eq_zero_of_le h,Nat.zero_div]

private theorem step_eq (v zp zn : ℕ) (hv : 0 < v) :
    ((((zp:ℤ)-zn)*(Slope.E0/Radar.S)+(v:ℤ)/2)/(v:ℤ)+offset).toNat = step v zp zn := by
  rw [← Int.add_mul_ediv_right _ _ (by omega),step,← div_nat _ _ _ hv]
  rw [show Slope.E0/Radar.S = 2^53 by decide +kernel]
  simp only [Int.natCast_add,Int.natCast_ediv,Int.natCast_mul,Int.natCast_pow,Nat.cast_ofNat]
  congr 2
  ring

private theorem limit_eq (u g : ℕ) :
    (((-(g:ℤ))-(-(u:ℤ)))/(Tint.R/Slope.P)+offset).toNat = (u+anchor-g)/2^32 := by
  rw [show Tint.R/Slope.P = 4294967296 by decide +kernel]
  unfold offset anchor
  omega

private theorem middle (c t : ℤ) (cut : Bool) :
    max (-26*Slope.P) (min c (if cut then min (-4*Slope.P) t else t)) =
    phase (lower (c+offset).toNat (cond cut (lower 360448 (t+offset).toNat) (t+offset).toNat)) := by
  cases cut <;> simp only [Bool.false_eq_true,if_false,if_true,cond_true,cond_false,phase,lower_eq,offset,
    show Slope.P = 16384 by decide +kernel] <;> omega

theorem idx_eq (x : Fixed) (y : Roof) (v zp zn : ℕ) (hv : 0 < v) (cut : Bool) :
    Slope.choose x.val y.val v ((zp:ℤ)-zn) cut = phase (idx x.u y.g v zp zn cut) := by
  unfold Slope.choose
  dsimp only [Fixed.val,Roof.val]
  rw [middle,limit_eq,step_eq _ _ _ hv]
  rfl

theorem idx_bound {u : ℕ} (h : u ≤ anchor) (g v zp zn : ℕ) (cut : Bool) :
    idx u g v zp zn cut ≤ 851968 := by
  unfold idx
  rw [lower_eq]
  apply min_le_of_left_le
  unfold anchor at *
  omega

theorem curve_bound {u : ℕ} (h : u ≤ anchor) (g i : ℕ) : curve u g i ≤ 53248 := by
  unfold curve anchor at *
  omega

private theorem curve_eq (u g i : ℕ) :
    ((-(g:ℤ)-(-(u:ℤ))-phase i*(Tint.R/Slope.P))/(Tint.R/Slope.L)).toNat = curve u g i := by
  rw [show Tint.R/Slope.P = 4294967296 by decide +kernel,
      show Tint.R/Slope.L = 68719476736 by decide +kernel]
  unfold phase offset curve anchor
  omega

theorem price_eq {E G} (t : Tables E G) (x : Fixed) (y : Roof) (i : ℕ)
    (hx : x.u ≤ anchor) :
    Slope.price table x.val y.val (phase i) = (price G x.u y.g y.hi i:ℤ) := by
  simp only [Slope.price,Fixed.val,Roof.val,curve_eq,t.curve _ (curve_bound hx _ _),
    price,lower_cast,Int.natCast_add,Int.natCast_ediv,Int.natCast_mul,
    Int.natCast_pow,Nat.cast_ofNat,Int.natCast_one,show Slope.unit = 65536 by decide +kernel,
    show Slope.Z*Slope.Z = 2^176*65536 by decide +kernel]
  rw [Int.mul_ediv_mul_of_pos_left _ _ (by decide +kernel)]

end TrackSlope
