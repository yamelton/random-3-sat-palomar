module

@[expose] public section
namespace TrackPanelStair

def cutsZ12 (i : Nat) : Nat :=
  (bif Nat.blt i 128 then
    (bif Nat.blt i 64 then
      1260
    else
      760)
  else
    (bif Nat.blt i 320 then
      500
    else
      (bif Nat.blt i 768 then
        240
      else
        0)))

end TrackPanelStair
