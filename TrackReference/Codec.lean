module
public import Std
@[expose] public section

namespace TrackReference.Scan

def matrix (T : List (List Int)) := (T.map List.toArray).toArray

end TrackReference.Scan
