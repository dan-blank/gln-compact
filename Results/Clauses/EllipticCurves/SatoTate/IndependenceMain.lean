import Results.Clauses.EllipticCurves.SatoTate.IndependenceOfEll
import Results.Clauses.GaloisRepresentations.SatoTateLaw.Main
import Results.Clauses.AutomorphicForms.CuspFormCorrespondence.GaloisMain
import AutomorphicForms.GeneralLinear.NumberFields.Statements.Complements.Theorem


theorem MainClauses.ArithmeticGeometry.Law.independence : MainClauses.ArithmeticGeometry.Law.Independence :=
  MainClauses.ArithmeticGeometry.Law.independence_of MainClauses.ArithmeticGeometry.SatoTateMaximalCompact.result.2.2.2.1 MainClauses.ArithmeticGeometry.SatoTateMaximalCompact.result.2.2.2.2.2 MainClauses.ArithmeticGeometry.galois_rep_definitions_comparison_holds
    (GeneralLinearForms.MainStatements₂.theorem_and_complements_of_transfers Collection.Top.transfers)
