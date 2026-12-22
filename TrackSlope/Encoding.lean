module
public import SatLift
import all SatLift
public import TrackStability.Arithmetic
import all TrackStability.Arithmetic
@[expose] public section


/-! Natural encodings for the signed slope inputs and cell outputs. -/
namespace TrackSlope
open ThreeSat ThreeSat.Enclosure

structure Up where
  hi : ℕ
  err : ℕ
  deriving Inhabited, Repr

def Up.val (y : Up) : Slope.Up := ⟨y.hi,y.err⟩

structure Fixed where
  u : ℕ
  e : ℕ
  hi : ℕ
  err : ℕ
  deriving Inhabited, Repr

def Fixed.val (x : Fixed) : Slope.Fixed := ⟨-(x.u:ℤ),x.e,⟨x.hi,x.err⟩⟩

structure Roof where
  g : ℕ
  hi : ℕ
  deriving Inhabited, Repr

def Roof.val (y : Roof) : Slope.Roof := ⟨-(y.g:ℤ),y.hi⟩

structure Cell where
  q : ℕ
  ap : ℕ
  an : ℕ
  vp : ℕ
  vn : ℕ
  a2 : ℕ
  b2 : ℕ
  e2 : ℕ
  deriving Inhabited, Repr

structure Cell.Correct (x : Cell) (z : Slope.Cell) : Prop where
  q : z.q = (x.q:ℤ)
  a : z.a = (x.ap:ℤ)-(x.an:ℤ)
  v : z.v = (x.vp:ℤ)-(x.vn:ℤ)
  a2 : z.a^2 = (x.a2:ℤ)
  b2 : z.b^2 = (x.b2:ℤ)
  e2 : z.e^2 = (x.e2:ℤ)

def table := Slope.guide (2*Slope.maxP) Slope.maxH

structure Tables (E : ℕ → Up) (G : ℕ → ℕ) : Prop where
  exp : ∀ i ≤ 851968, Radar.get table.exp i = (E i).val
  curve : ∀ j ≤ 53248, Linear.val table.curve j = (G j:ℤ)

abbrev anchor : ℕ := 1829587348619264
abbrev offset : ℕ := 425984

def lower (a b : ℕ) := Nat.sub a (Nat.sub a b)

theorem lower_eq (a b : ℕ) : lower a b = min a b := by
  change a-(a-b) = min a b
  omega

theorem lower_cast (a b : ℕ) : (lower a b:ℤ) = min (a:ℤ) (b:ℤ) := by
  rw [lower_eq,Nat.cast_min]

end TrackSlope
