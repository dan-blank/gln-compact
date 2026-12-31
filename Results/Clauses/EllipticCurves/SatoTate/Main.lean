import Results.Clauses.EllipticCurves.SatoTate.Assembly
import Results.Clauses.EllipticCurves.SatoTate.Measures
import Results.Clauses.EllipticCurves.SatoTate.Portmanteau
import Results.Clauses.EllipticCurves.SatoTate.CompactSubgroupsSL2
import Results.Clauses.EllipticCurves.SatoTate.InertPrimes
import Results.Clauses.EllipticCurves.ComplexMultiplication.DefinitionFieldOnTorsion
import Results.Clauses.EllipticCurves.ComplexMultiplication.DefinitionFieldTateModule
import Results.Clauses.EllipticCurves.ComplexMultiplication.AutomorphismDefinitionField
import Results.Clauses.EllipticCurves.SatoTate.ThreeLaws
import Results.Clauses.EllipticCurves.SatoTate.IndependenceMain
import Results.Clauses.Statements.Definitions.ChosenObjects


namespace MainClauses.ArithmeticGeometry.Law

theorem result : Result ∧ Words :=
  have three := st_three st_measure (GeneralLinearForms.MainStatements₂.theorem_and_complements_of_transfers Collection.Top.transfers)
  have special := st_special st_limit
  have curves := curves_of st_measure st_group st_density st_inert st_level st_limit special SatoTateMaximalCompact.result.1 three.1
  ⟨⟨curves, examples_of st_measure special curves three.2, FontaineMazurTheory.satoTateForEllipticCurves, hecke_of st_measure curves, independence⟩, words⟩

end MainClauses.ArithmeticGeometry.Law
