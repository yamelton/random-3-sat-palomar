module
public import TrackSharpSum.Suffix
import all TrackSharpSum.Suffix
@[expose] public section


namespace TrackSharpSum
open TrackMidpoint
set_option Elab.async false
set_option maxHeartbeats 0
set_option maxRecDepth 65536

theorem suffix0 (w : Nat) (hw : allowed w=true) : suffix (rear 0) w = read word0 w :=
  suffix_checked 0 word0 (by decide +kernel) w hw

theorem suffix1 (w : Nat) (hw : allowed w=true) : suffix (rear 1) w = read word1 w :=
  suffix_checked 1 word1 (by decide +kernel) w hw

#print axioms suffix0
#print axioms suffix1
end TrackSharpSum

