module
public import ThreeSat.Numeric.Square
import all ThreeSat.Numeric.Square
@[expose] public section


/-!
Scalar functions of the two independent fields at a variable. The two
rational constants can be chosen independently. The coefficient estimates
below use γ = 7/25 and a = 2/5.
-/

namespace ThreeSat.Stability

structure Row where
  c : ℤ
  v1 : ℤ
  v2 : ℤ
  v3 : ℤ
  v4 : ℤ
  v5 : ℤ
  m10 : ℤ
  m11 : ℤ
  m20 : ℤ
  m21 : ℤ
  m22 : ℤ
  deriving Inhabited, Repr

def denom : ℤ := 10^6

noncomputable section

def γ : ℝ := 7/25
def a : ℝ := 2/5

def norm (A B : ℝ) : ℝ := A+B-A*B
def root (A B : ℝ) : ℝ := A*(1-B) / norm A B
def free (u w : ℝ) : ℝ := 1-u-w
def inc (u w z : ℝ) : ℝ := (u+free u w*z)/(1-w*z)
def dec (u z : ℝ) : ℝ := u*(1-z)/(1-u*z)
def h (t : ℝ) := 1/((1-t)*(1-γ*t))
def g (t : ℝ) := 1/(1-a*t)

def d (u w : ℝ) := (u+γ*free u w)/(1-γ*w)
def e (u : ℝ) := (1-γ)*u/(1-γ*u)
def c (u w : ℝ) := (w+a*free u w)/(1-a*u)
def base₁ (u w : ℝ) := (1-u)*(1-u)*(1-w)/(1-γ*w)
def base₂ (u : ℝ) := u*u*(1-u)/(1-γ*u)
def base₃ (u w : ℝ) := free u w/(1-a*u)

/-- The coefficient of z^j in 1/((1-uz)^2 (1-vz)). -/
def term (u v : ℝ) : ℕ → ℝ
  | 0 => 1
  | j+1 => v*term u v j + (j+2:ℕ)*u^(j+1)

/-- The coefficient after multiplying by one further factor 1/(1-z). -/
def prefixSum (u v : ℝ) : ℕ → ℝ
  | 0 => 1
  | j+1 => prefixSum u v j + term u v (j+1)

def B (j : ℕ) (u w : ℝ) :=
  base₁ u w * prefixSum u (d u w) j + base₂ u * term u (e u) j
def C (j : ℕ) (u w : ℝ) := base₃ u w * c u w ^ j

/-- A dual upper bound for a single coefficient. The inputs A and B are
independent. Only their first two moments are needed. -/
def Row.value (r : Row) (U V x : ℝ) : ℝ :=
  r.c + x*(r.v1 + x*(r.v2 + x*(r.v3 + x*(r.v4 + x*r.v5)))) +
    U*(r.m10 + V*r.m11 + U*(r.m20 + V*(r.m21 + V*r.m22)))

def Majorizes (p : ℝ → ℝ → ℝ) (r : Row) : Prop :=
  ∀ U V : ℝ, U ∈ Set.Ioc (0:ℝ) 1 → V ∈ Set.Ioc (0:ℝ) 1 →
    (denom:ℝ)*(p (root U V) (root V U) + p (root V U) (root U V)) ≤
      r.value U V (root U V) + r.value V U (root V U)

end

namespace Check

open ThreeSat.Numeric Plane

def one := const 1
def g₀ := rat 7 25
def a₀ := rat 2 5

def dual (r : Row) (U V x : Plane) :=
  const r.c + x*(const r.v1 + x*(const r.v2 + x*(const r.v3 + x*(const r.v4 + x*const r.v5)))) +
    U*(const r.m10 + V*const r.m11 + U*(const r.m20 + V*(const r.m21 + V*const r.m22)))

structure Coefs where
  pow : Plane
  plus : Plane
  total : Plane
  minus : Plane

def init : Coefs := ⟨one,one,one,one⟩

def step (u D E : Plane) (j : ℕ) (z : Coefs) : Coefs :=
  let p := z.pow * u
  let k := times (↑(j+2:ℕ)) p
  let t := D*z.plus + k
  ⟨p, t, z.total + t, E*z.minus + k⟩

def atOrder (u D E : Plane) : ℕ → Coefs
  | 0 => init
  | j+1 => step u D E j (atOrder u D E j)

def power (x : Plane) : ℕ → Plane
  | 0 => one
  | j+1 => power x j * x

def iCoef (j : ℕ) (u w : Plane) :=
  let F := one-u-w
  let u' := one-u
  let w' := one-w
  let v := one-g₀*w
  let z := one-g₀*u
  let D := (u+g₀*F).quot v
  let E := ((one-g₀)*u).quot z
  let cs := atOrder u D E j
  (u'*u'*w').quot v * cs.total + (u*u*u').quot z * cs.minus

def jCoef (j : ℕ) (u w : Plane) :=
  let F := one-u-w
  let v := one-a₀*u
  F.quot v * power ((w+a₀*F).quot v) j

/-- Parameterize the ordered half of the field square by A=x and B=xy.
The full square follows by symmetry. The new denominator is always ≥ 1. -/
def test (f : Plane → Plane → Plane) (r : Row) (x y : Plane) : Bool :=
  let V := x*y
  let Z := one+y-V
  let u := (one-V).quot Z
  let w := ((one-x)*y).quot Z
  let residual := dual r x V u + dual r V x w - times denom (f u w + f w u)
  decide (0 ≤ residual.low)

def check (f : ℕ → Plane → Plane → Plane) (j : ℕ) (r : Row) (depth : ℕ := 14) :=
  square (test (f j) r) depth

end Check

end ThreeSat.Stability
