module
public import TrackGrams.GramRows
public import TrackGrams.LiteralWeights
public import TrackGrams.LiteralAverages
public import TrackGrams.LiteralGram
public import TrackGrams.GramPrefix
public import TrackGrams.Fourier
@[expose] public section


namespace TrackGrams

noncomputable def catalog : Catalog :=
  ⟨GramData.table,largeOnly GramValues.table,RawAverages.table,CellWeights.table⟩

theorem catalog_ok : catalog.OK :=
  ⟨GramData.valid,large_gram GramValues.valid,averages_literal Polynomials.valid RawAverages.valid,
   weight_literal measuredDecay_ok CellWeights.valid⟩

#print axioms catalog_ok

end TrackGrams
