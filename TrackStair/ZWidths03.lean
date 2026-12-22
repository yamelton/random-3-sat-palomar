module

@[expose] public section
namespace TrackPanelStair

def cutsZ03 (i : Nat) : Nat :=
  (bif Nat.blt i 192 then
    (bif Nat.blt i 64 then
      1460
    else
      (bif Nat.blt i 128 then
        640
      else
        480))
  else
    (bif Nat.blt i 384 then
      320
    else
      (bif Nat.blt i 832 then
        160
      else
        0)))

end TrackPanelStair
