import Results.Clauses.GaloisRepresentations.SatoTateLaw.MixedRepresentations
import Results.Clauses.GaloisRepresentations.SatoTateLaw.PureRepresentations
import Results.Clauses.GaloisRepresentations.SatoTateLaw.IntegralRepresentations
import Results.Clauses.GaloisRepresentations.SatoTateLaw.Eigenvalues
import Results.Clauses.GaloisRepresentations.SatoTateLaw.GeometricRepresentations
import Results.Clauses.AutomorphicForms.IsobaricReciprocity.Main


namespace MainClauses.ArithmeticGeometry.SatoTateMaximalCompact

theorem result : Result :=
  have unitary := st_unitary st_part (st_compact zariskiClosureProperties_holds)
  ⟨pure_of law, integral_of law, polynomials_of unitary (pure_of law), geometric_of law, cohomology_of law,
    isobaric_of isobaricReciprocity unitary (geometric_of law)⟩

end MainClauses.ArithmeticGeometry.SatoTateMaximalCompact
