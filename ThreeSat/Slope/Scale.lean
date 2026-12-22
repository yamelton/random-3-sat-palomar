module
public import ThreeSat.Slope.Point
import all ThreeSat.Slope.Point
@[expose] public section

open Set Filter Finset Real Metric
open scoped Classical Topology
noncomputable section

namespace ThreeSat.Slope

open ThreeSat.Stencil ThreeSat.Enclosure ThreeSat.Packet ThreeSat.Linear
open scoped ComplexConjugate
set_option exponentiation.threshold 1024

open MeasureTheory ThreeSat.Info ThreeSat.Tree ThreeSat.Mellin ThreeSat.Thin ThreeSat.Coordinate
open scoped NNReal

open ThreeSat.Radar ThreeSat.Analytic ThreeSat.Spectrum ThreeSat.Weights

open ThreeSat.Stability ThreeSat.Hardy ThreeSat.Reference ThreeSat.Quadrature ThreeSat.Mesh

open ThreeSat.Tint


def mass (v : ℤ) := lift v (Radar.W^2)

def cq (c : Cell) := lift c.q unit
def ca (c : Cell) := lift c.a S
def cb (c : Cell) := lift c.b B0
def cv (c : Cell) := lift c.v V0
def ce (c : Cell) := lift c.e E0

theorem Epos : 0 < (E0:ℝ) := by norm_num [E0,Radar.W,P]
theorem Bpos : 0 < (B0:ℝ) := by norm_num [B0,A0,Radar.W,Z,R]
theorem Vpos : 0 < (V0:ℝ) := by norm_num [V0,A0,E0,Radar.W,Z,P]

def entry (T : Guide) (p : ℤ) := get T.exp (p+maxP).toNat

theorem scale_e (z v p : ℤ) :
    lift (z*(E0/S)-v*p) E0 = lift z S - mass v * lift p P := by
  norm_num [mass,lift,E0,S,P,Radar.W]
  ring

theorem scale_v (a b : Up) (v q e p : ℤ) :
    lift (v*v*a.top*(b.top-Z-p*(Z/P))*P+
      (v*(a.top*(b.top-Z))+q*e*(A0/(2*unit*E0)))*e) V0 =
    mass v ^ 2 * con a b (lift p P) +
      (mass v * lin a b + lift q unit * lift e E0 /2) * lift e E0 := by
  norm_num [mass,lift,lin,con,hi,V0,A0,E0,unit,P,Z,Radar.W]
  ring

theorem scale_a (a b : Up) (v q e : ℤ) :
    |mass v*lin a b + lift q unit *lift e E0 -
      lift ((v*(a.top*(b.top-Z))+2*(q*e*(A0/(2*unit*E0))))/(A0/S)) S| ≤ 1/(S:ℝ) := by
  rw [abs_sub_comm]
  have he := lift_round (v*(a.top*(b.top-Z))+2*(q*e*(A0/(2*unit*E0))))
    (show (0:ℝ) < ↑(A0/S) by norm_num [A0,S,Z,Radar.W]) S_pos
  convert he using 3
  norm_num [mass,lift,lin,hi,A0,E0,unit,S,P,Z,Radar.W]
  ring

theorem scale_b (x : Fixed) (a : Up) (v : ℤ) :
    lift (v*((x.eu.top*a.err+x.eu.err*mag (a.top-Z))*R+
      mag (x.eu.top*(a.top-Z))*x.e)+B0/S) B0 =
    mass v*debt x a + 1/(S:ℝ) := by
  unfold mass debt lin hi err
  simp only [lift,magnitude,Int.cast_add,Int.cast_mul,Int.cast_sub,abs_mul,abs_div]
  rw [show (a.top:ℝ)/Z-1=((a.top:ℝ)-Z)/Z by rw [sub_div,div_self Zpos.ne'],abs_div]
  norm_num [B0,A0,R,S,Z,Radar.W]
  ring

end ThreeSat.Slope
