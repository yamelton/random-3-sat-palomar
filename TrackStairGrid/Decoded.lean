module
public import TrackStair.Model
import all TrackStair.Model
@[expose] public section


namespace TrackStair
open ThreeSat Packet Radar Linear TrackBatch TrackMidpoint TrackStability Cascade
open TrackPower TrackPower.Window

noncomputable def decoded (m : Widths) (x : ℕ → Bag) (i j : ℕ) (b : Bool) :=
  removeAt (m i) (x i) j b (((rearColumns j).get b).take (m i)).total

end TrackStair
