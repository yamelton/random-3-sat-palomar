module
public import TrackGrams.ThreePivot
import all TrackGrams.ThreePivot
public import TrackGrams.ReadySmall
import all TrackGrams.ReadySmall
@[expose] public section


namespace TrackGrams
open SPA.Global

theorem passed004 : decide (certifiedBlocks 3 4=true)=true :=
  proof_small (code:=0) (T:=12) (count:=4) TrackPanels.v3 rfl rfl rfl (by decide)
    catalog_ok threeFrames_ok ThreeSlices.valid ThreePacks.valid ThreeEntries.valid ThreePivot.valid

#print axioms passed004
end TrackGrams
