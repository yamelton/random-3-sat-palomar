module

@[expose] public section
namespace TrackPanelStair

def cutsZ04 (i : Nat) : Nat :=
  (bif Nat.blt i 192 then
    (bif Nat.blt i 64 then
      1420
    else
      560)
  else
    (bif Nat.blt i 704 then
      280
    else
      0))

end TrackPanelStair

