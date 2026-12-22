module
public import TrackStair.Rows
public meta import TrackStair.Rows
public import TrackStair.ZPoint10
public meta import TrackStair.ZPoint10
public import TrackPower.Read10
public meta import TrackPower.Read10
@[expose] public section


set_option Elab.async false
set_option maxHeartbeats 0
set_option maxRecDepth 8192
set_option pp.maxSteps 5000

run_cmd Lean.Elab.Command.liftCoreM do
  TrackStair.Build.checkRows "Z10" ThreeSat.Window.band10 #[1120,660,660,440,220,220,220,220,220,220,0,0,0,0] 0 850
