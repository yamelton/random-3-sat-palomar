module
public import TrackGrams.TestSegments
public import TrackGrams.ScalarOrbit
@[expose] public section


namespace TrackGrams

theorem data : Data := ⟨checkedSegments,checkedScalarOrbit⟩

#print axioms data
end TrackGrams
