import Results.Clauses.GaloisRepresentations.CompatibleSystems.InductionAssembly
import Results.Clauses.AutomorphicForms.IsobaricReciprocity.Main


theorem MainClauses.ArithmeticGeometry.induction : MainClauses.ArithmeticGeometry.Inductions ∧ MainClauses.ArithmeticGeometry.AlgebraicInduction :=
  ⟨MainClauses.ArithmeticGeometry.System.inductions, MainClauses.ArithmeticGeometry.System.algebraicInduction_of MainClauses.ArithmeticGeometry.isobaricReciprocity⟩
