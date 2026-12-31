import Results.Clauses.GaloisRepresentations.LGroup.ParameterExtension
import Results.Clauses.GaloisRepresentations.LGroup.CyclicDescent
import Results.Clauses.GaloisRepresentations.LGroup.CliffordTheory
import Results.Clauses.AutomorphicForms.Functoriality.Main


open MainClauses.ArithmeticGeometry.LGroupGaloisRepresentations in
theorem MainClauses.ArithmeticGeometry.descents : Words ∧ Descents :=
  ⟨words, transfers_holds, exactOperations.2, extension transfers_holds isobaricReciprocity operations, cyclicDescent transfers_holds,
    clifford transfers_holds transfers_formal exactOperations.2.2.2.1, otherForms grand_riemann_hypothesis_holds⟩
