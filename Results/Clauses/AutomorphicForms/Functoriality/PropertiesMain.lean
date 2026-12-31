import Results.Clauses.AutomorphicForms.Functoriality.Main
import Results.Clauses.AutomorphicForms.Functoriality.UnitaryTrick
import Results.Clauses.AutomorphicForms.Functoriality.PowerEigenvalues
import Results.Clauses.AutomorphicForms.Functoriality.FormalProperties
import Results.Clauses.AutomorphicForms.Functoriality.InducedWeilDeligne


open MainClauses.ArithmeticGeometry.FunctorialOperations in
theorem MainClauses.ArithmeticGeometry.exactLiftsMore : Words ∧ OperationsAndLiftsProperties :=
  have O := exactOperations.2
  have L := exactLifts.2
  ⟨words, O, L, unitaryTrick, eigenvalues st_alg examples, formalLifts st_alg O.2.2.1 O.2.2.2.2.1 L.2.2.2.2.1,
    inducedWeilDeligne st_wd O.2.2.2.2.2.1 O.2.2.2.2.2.2.2.2.2.2, pureComposite L.2.2.2.2.1⟩
