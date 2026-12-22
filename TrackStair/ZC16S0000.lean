module
public import TrackStair.Rows
public meta import TrackStair.Rows
public import TrackStair.ZPoint16
public meta import TrackStair.ZPoint16
public import TrackPower.Read16
public meta import TrackPower.Read16
@[expose] public section


set_option Elab.async false
set_option maxHeartbeats 0
set_option maxRecDepth 8192
set_option pp.maxSteps 5000

run_cmd Lean.Elab.Command.liftCoreM do
  TrackStair.Build.checkRows "Z16" ThreeSat.Window.band16 #[1180,840,680,500,500,500,340,340,340,160,160,160,160,160,160,160,160,160,160,0,0,0] 0 1400
