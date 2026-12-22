module

@[expose] public section
namespace TrackPanelStair

def cutsZ11 (i : Nat) : Nat :=
  (bif Nat.blt i 128 then
    (bif Nat.blt i 64 then
      1160
    else
      700)
  else
    (bif Nat.blt i 256 then
      460
    else
      (bif Nat.blt i 704 then
        220
      else
        0)))

end TrackPanelStair
