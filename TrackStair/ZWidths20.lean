module

@[expose] public section
namespace TrackPanelStair

def cutsZ20 (i : Nat) : Nat :=
  (bif Nat.blt i 256 then
    (bif Nat.blt i 64 then
      1280
    else
      (bif Nat.blt i 128 then
        1020
      else
        760))
  else
    (bif Nat.blt i 576 then
      500
    else
      (bif Nat.blt i 1472 then
        240
      else
        0)))

end TrackPanelStair

