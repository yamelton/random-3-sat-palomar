module

@[expose] public section
namespace TrackPanelStair

def cutsZ13 (i : Nat) : Nat :=
  (bif Nat.blt i 128 then
    (bif Nat.blt i 64 then
      1060
    else
      780)
  else
    (bif Nat.blt i 320 then
      520
    else
      (bif Nat.blt i 832 then
        260
      else
        0)))

end TrackPanelStair
