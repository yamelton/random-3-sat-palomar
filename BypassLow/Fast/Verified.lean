module
public import BypassLow.Fast.Gap
import all BypassLow.Fast.Gap
public import Bypass21.Result
import all Bypass21.Result
public import TrackStair.ZClose03
import all TrackStair.ZClose03
public import TrackStair.ZClose04
import all TrackStair.ZClose04
public import TrackStair.ZClose05
import all TrackStair.ZClose05
public import TrackStair.ZClose06
import all TrackStair.ZClose06
public import TrackStair.ZClose07
import all TrackStair.ZClose07
public import TrackStair.ZClose08
import all TrackStair.ZClose08
public import TrackStair.ZClose09
import all TrackStair.ZClose09
public import TrackStair.ZClose10
import all TrackStair.ZClose10
public import TrackStair.ZClose11
import all TrackStair.ZClose11
public import TrackStair.ZClose12
import all TrackStair.ZClose12
public import TrackStair.ZClose13
import all TrackStair.ZClose13
public import TrackStair.ZClose14
import all TrackStair.ZClose14
public import TrackStair.ZClose15
import all TrackStair.ZClose15
public import TrackStair.ZClose16
import all TrackStair.ZClose16
public import TrackStair.ZClose17
import all TrackStair.ZClose17
public import TrackStair.ZClose18
import all TrackStair.ZClose18
public import TrackStair.ZClose19
import all TrackStair.ZClose19
public import TrackStair.ZClose20
import all TrackStair.ZClose20
@[expose] public section


namespace BypassFast

theorem ready : Evidence where
  high := Bypass21.tested
  b03 := TrackStair.WZ03.ready
  b04 := TrackStair.WZ04.ready
  b05 := TrackStair.WZ05.ready
  b06 := TrackStair.WZ06.ready
  b07 := TrackStair.WZ07.ready
  b08 := TrackStair.WZ08.ready
  b09 := TrackStair.WZ09.ready
  b10 := TrackStair.WZ10.ready
  b11 := TrackStair.WZ11.ready
  b12 := TrackStair.WZ12.ready
  b13 := TrackStair.WZ13.ready
  b14 := TrackStair.WZ14.ready
  b15 := TrackStair.WZ15.ready
  b16 := TrackStair.WZ16.ready
  b17 := TrackStair.WZ17.ready
  b18 := TrackStair.WZ18.ready
  b19 := TrackStair.WZ19.ready
  b20 := TrackStair.WZ20.ready

#print axioms ready
end BypassFast
