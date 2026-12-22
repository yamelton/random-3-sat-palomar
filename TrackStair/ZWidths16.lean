module

@[expose] public section
namespace TrackPanelStair

def cutsZ16 (i : Nat) : Nat :=
  (bif Nat.blt i 192 then
    (bif Nat.blt i 64 then
      1180
    else
      (bif Nat.blt i 128 then
        840
      else
        680))
  else
    (bif Nat.blt i 576 then
      (bif Nat.blt i 384 then
        500
      else
        340)
    else
      (bif Nat.blt i 1216 then
        160
      else
        0)))

end TrackPanelStair
