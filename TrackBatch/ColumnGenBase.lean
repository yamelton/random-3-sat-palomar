module
public import TrackBatch.ColumnCheck
import all TrackBatch.ColumnCheck
@[expose] public section


namespace TrackBatch.Columns
open ThreeSat ThreeSat.Enclosure ThreeSat.Batch

/-- Propose all four words and the two auxiliary error words in one
pass. Soundness will use the separate rowOK check on those integers. -/
def proposeRow (a : Bool) (p : Weights.Key) (w : Box) : Row × Radii := Id.run do
  let z := Weights.node a 20 p
  let mut u := Row.mk 0 0 0 0
  let mut e := Radii.mk 0 0
  let mut v := Weights.values a 20 p 0
  for m in [:orders a] do
    let shift := 280*m
    let put := fun z L x => z + (encode L x <<< shift)
    u := ⟨put u.xR xLimit v.re, put u.xI xLimit v.im,
          put u.yR yLimit (w*v.re), put u.yI yLimit (w*v.im)⟩
    e := ⟨e.r + (v.re.err.toNat <<< (40*m)), e.i + (v.im.err.toNat <<< (40*m))⟩
    let k := if a then m+2 else m
    v := ((factor z k) * v).div (k+1)
  return (u,e)

end TrackBatch.Columns
