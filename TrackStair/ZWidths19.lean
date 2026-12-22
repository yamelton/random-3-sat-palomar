module

@[expose] public section
namespace TrackPanelStair

def cutsZ19 (i : Nat) : Nat :=
  (bif Nat.blt i 320 then
    (bif Nat.blt i 64 then
      1140
    else
      (bif Nat.blt i 128 then
        920
      else
        680))
  else
    (bif Nat.blt i 512 then
      460
    else
      (bif Nat.blt i 1536 then
        220
      else
        0)))

end TrackPanelStair
