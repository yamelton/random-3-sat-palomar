module

@[expose] public section
namespace TrackPanelStair

def cutsZ17 (i : Nat) : Nat :=
  (bif Nat.blt i 320 then
    (bif Nat.blt i 64 then
      1080
    else
      (bif Nat.blt i 128 then
        720
      else
        540))
  else
    (bif Nat.blt i 512 then
      360
    else
      (bif Nat.blt i 1280 then
        180
      else
        0)))

end TrackPanelStair
