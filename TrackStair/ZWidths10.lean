module

@[expose] public section
namespace TrackPanelStair

def cutsZ10 (i : Nat) : Nat :=
  (bif Nat.blt i 192 then
    (bif Nat.blt i 64 then
      1120
    else
      660)
  else
    (bif Nat.blt i 256 then
      440
    else
      (bif Nat.blt i 640 then
        220
      else
        0)))

end TrackPanelStair
