module
public import ThreeSat.Limit.Facts
import all ThreeSat.Limit.Facts
@[expose] public section


/-! The retained windows end at 0.19810000. -/
namespace Bypass21
open ThreeSat ThreeSat.Info ThreeSat.Tree ThreeSat.Prior ThreeSat.Limit

theorem upper {E : Experiment} {U : Process} {P : PriorTable}
    (s : Data E U P) (hs : 98512/10^8 < Curvature.shortfall E.warning) :
    Coordinate.H E.warning ≤ atH 19810000 := by
  rw [Curvature.shortfall] at hs
  rw [atH_eq,Int.cast_ofNat]
  linarith only [H_limit s.prior s.table s.paid,hs]

end Bypass21
