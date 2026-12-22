module

@[expose] public section
namespace TrackPanelStair

def cutsZ18 (i : Nat) : Nat :=
  (bif Nat.blt i 256 then
    (bif Nat.blt i 64 then
      1200
    else
      (bif Nat.blt i 128 then
        800
      else
        600))
  else
    (bif Nat.blt i 576 then
      400
    else
      (bif Nat.blt i 1408 then
        200
      else
        0)))

end TrackPanelStair
