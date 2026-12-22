module
public import SPAnalysis.FiveGramTests
public import GlobalChecks
@[expose] public section


namespace SPA.Global

/-- Both endpoint tests used in the five-clause-length argument return actual
traces of the spectral comparison, including their positive-pivot certificates. -/
theorem verified_five_tests : Nonempty FiveTests := five_test_witnesses five_two_gram_blocks

end SPA.Global
