module

@[expose] public section
namespace TrackPanelStair

def cutsZ14 (i : Nat) : Nat :=
  (bif Nat.blt i 128 then
    (bif Nat.blt i 64 then
      1160
    else
      860)
  else
    (bif Nat.blt i 320 then
      580
    else
      (bif Nat.blt i 896 then
        280
      else
        0)))

end TrackPanelStair
