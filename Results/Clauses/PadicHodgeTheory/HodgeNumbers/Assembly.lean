import Results.Clauses.PadicHodgeTheory.HodgeNumbers.HodgeTateWeights
import Results.Clauses.PadicHodgeTheory.HodgeNumbers.ConormalSequence
import Results.Clauses.PadicHodgeTheory.HodgeNumbers.JacobianCriterion
import Results.Clauses.PadicHodgeTheory.HodgeNumbers.ProjectiveCharts
import Results.Clauses.PadicHodgeTheory.HodgeNumbers.IntegralEquations
import Results.Clauses.PadicHodgeTheory.HodgeNumbers.DeRhamVanishing
import AutomorphicForms.GeneralLinear.NumberFields.Statements.Representations.Theorem
import GaussianModel.RankTwo.CombinedTheorems


theorem MainClauses.ArithmeticGeometry.Hodge.result_of (h : MainClauses.ArithmeticGeometry.PureMotives) : MainClauses.ArithmeticGeometry.Hodge.Result :=
  ⟨h.2.1, glue (s_equations (s_homogeneous s_conormal) s_charts s_points) s_vanish LocalLanglandsTheory.compatibilityPrerequisites_holds.inn LocalLanglandsTheory.compatibilityPrerequisites_holds.dn (GeneralLinearForms.MainStatements₂.representations_theorem_of_transfers Collection.Top.transfers) h.2.2.2.2.1⟩
