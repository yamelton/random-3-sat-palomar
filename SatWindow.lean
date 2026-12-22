module
public import SatLow
import all SatLow
public import SatValue
import all SatValue
public import SatOmit
import all SatOmit
@[expose] public section


/-! A certificate for a closed interval of the information coordinate.
The approximate center and all the tuning parameters are free inputs. -/
namespace ThreeSat.Window
open Packet Prior Radar Cascade Linear

def decode (s : String) : Big :=
  let v := s.toUTF8
  tab (v.size/8) fun k => (takeBits v (8*k) 8 0:Int)
def inputs (l : Array String) : Limit.Inputs := l.map decode

def g (v : Limit.Coeff) (P : PriorTable) (N M : Nodes) (b : Band) (X : Limit.Inputs) :=
  Limit.rows v P N M b.h0 X

def shifts (P : PriorTable) (N M : Nodes) (G : Limit.Grid) (b : Band) :=
  Roll.shiftArr N M P G b.pol

def rows (T : Phase.Table) (N M : Nodes) (A B : Chart) (b : Band) (F : Phase.Table) :=
  Slope.grid (Slope.guide (2*Slope.maxP) Slope.maxH) (Slope.catalog T) (Slope.ceils T b.gas)
    b.pol b.zone A B N.size M.size b.r b.s F

def analyse (T : Phase.Table) (N M : Nodes) (A B : Chart) (b : Band) (F : Phase.Table) :=
  Slope.answer A N.size M.size b.r (rows T N M A B b F)

def early (N M : Nodes) (A B : Chart) (b : Band) (G : Limit.Grid) (F : Phase.Table) :=
  params b && Midpoint.covers A B b.r b.s b.omitted && Limit.fine N M G &&
    Limit.gasCheck b.h1 b.t b.gas && Roll.shiftTest N M F

def check (v : Limit.Coeff) (P : PriorTable) (T : Phase.Table)
    (N M : Nodes) (A B : Chart) (b : Band) (X : Limit.Inputs) :=
  let G := g v P N M b X
  let F := shifts P N M G b
  early N M A B b G F &&
    (let y := analyse T N M A B b F
     decide ((Value.score N M P G b y).hi * 10^9 ≤ -54 * Enclosure.D) && Cascade.verify A B N M G b y.prices)

end ThreeSat.Window
