module

@[expose] public section
namespace TrackPanelStair

def cutsZ08 (i : Nat) : Nat :=
  (bif Nat.blt i 128 then
    (bif Nat.blt i 64 then
      1380
    else
      680)
  else
    (bif Nat.blt i 192 then
      460
    else
      (bif Nat.blt i 704 then
        220
      else
        0)))

end TrackPanelStair
