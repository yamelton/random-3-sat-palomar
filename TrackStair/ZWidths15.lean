module

@[expose] public section
namespace TrackPanelStair

def cutsZ15 (i : Nat) : Nat :=
  (bif Nat.blt i 320 then
    (bif Nat.blt i 64 then
      900
    else
      600)
  else
    (bif Nat.blt i 960 then
      300
    else
      0))

end TrackPanelStair
