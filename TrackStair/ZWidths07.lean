module

@[expose] public section
namespace TrackPanelStair

def cutsZ07 (i : Nat) : Nat :=
  (bif Nat.blt i 192 then
    (bif Nat.blt i 64 then
      1340
    else
      440)
  else
    (bif Nat.blt i 640 then
      220
    else
      0))

end TrackPanelStair
