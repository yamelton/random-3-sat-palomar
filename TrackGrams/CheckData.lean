module
public import TrackGrams.TestSegments
import all TrackGrams.TestSegments
public import TrackGrams.ScalarOrbit
import all TrackGrams.ScalarOrbit
@[expose] public section


namespace TrackGrams

theorem data : Data := ⟨checkedSegments,checkedScalarOrbit⟩

#print axioms data
end TrackGrams
