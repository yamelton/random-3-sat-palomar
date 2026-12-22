module

@[expose] public section
namespace TrackPanelStair

def cutsZ06 (i : Nat) : Nat :=
  (bif Nat.blt i 192 then
    (bif Nat.blt i 64 then
      1200
    else
      480)
  else
    (bif Nat.blt i 704 then
      240
    else
      0))

end TrackPanelStair
