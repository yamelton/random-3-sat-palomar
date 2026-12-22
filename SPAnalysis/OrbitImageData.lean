module
public import SPAnalysis.OrbitInputTrace
import all SPAnalysis.OrbitInputTrace
public import SPAnalysis.OrbitMatricesSound
import all SPAnalysis.OrbitMatricesSound
@[expose] public section


set_option maxHeartbeats 4000000
set_option maxRecDepth 8000
namespace SPA.Global
open ThreeBox

def radiiPart (v : InputBox) (low : Bool) :=
  v.radii.mapIdx fun i b => if low then (if i<24 then b else 0) else (if i<24 then 0 else b)

attribute [local irreducible] mapPoints dampingArray coordinateResult coordinateError
set_option genSizeOf false in
structure ImageTrace (m : OrbitMatrices) (d : Domain) (b o : Box) where
  v : InputBox
  input : InputTrace b d v
  X : Array Grid
  curve : Array Grid
  head : Array Grid
  rest : Array Grid
  y : Array Grid
  density : Array Grid
  errors : Array Grid
  jac : Array Grid
  xmap : mapPoints m.coeff v.center=some X
  cmap : mapPoints m.curvature v.top=some curve
  hmap : mapPoints m.absCoeff (radiiPart v true)=some head
  rmap : mapPoints m.absCoeff (radiiPart v false)=some rest
  ymap : mapPoints m.weights ((dampingArray m v X curve head rest).map (·.center))=some y
  dmap : mapPoints m.weights ((dampingArray m v X curve head rest).map (·.density))=some density
  emap : mapPoints m.absWeights ((dampingArray m v X curve head rest).map (·.error))=some errors
  jmap : mapPoints m.products ((dampingArray m v X curve head rest).map (·.linear))=some jac
  length : o.size=64
  at_coord : ∀ r<64,o[r]! = coordinateResult m (dampingArray m v X curve head rest) y r
    (coordinateError m v (dampingArray m v X curve head rest) density errors jac r)

end SPA.Global
