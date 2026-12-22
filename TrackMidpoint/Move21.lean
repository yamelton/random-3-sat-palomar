module
public import SatPrice
import all SatPrice
@[expose] public section


/-! Integer move bounds for the adjacent window. -/
namespace Bypass21
open ThreeSat ThreeSat.Enclosure ThreeSat.Phase ThreeSat.Weights

def move (p : Key) :=
  let v := base p.1
  let w := freq 20 p.2
  Discount.ceilExp ((v*v + w*w) * Box.rat 390 10000)

def moves := arr Discount.G fun i => move (Discount.coord i)

end Bypass21
