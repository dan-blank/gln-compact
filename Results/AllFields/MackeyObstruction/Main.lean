import Results.AllFields.Descent.Main
import Results.AllFields.Covers.Main
import Results.AllFields.MackeyObstruction.ParameterExtension
import Results.AllFields.MackeyObstruction.BaseChangeInductionLaws
import Results.AllFields.MackeyObstruction.SchurProjectiveRepresentations
import Results.AllFields.MackeyObstruction.GaloisTransgression
import Results.AllFields.MackeyObstruction.TransgressionSurjective
import Results.AllFields.MackeyObstruction.DescentOfSums
import Results.AllFields.MackeyObstruction.CliffordCorrespondence
import Results.AllFields.MackeyObstruction.Obstruction
import Results.AllFields.MackeyObstruction.CuspidalityCriterion


open MainClauses.ArithmeticGeometry in
theorem SectionsAndComplements.Close.Gu.result : SectionsAndComplements.Close.Gu.Descents ∧ SectionsAndComplements.Close.Gu.Products :=
  ⟨glue DescentOverNumberFields.result twistedDescent.2.2.1 (extension AllSums.groups transfers_holds.2.2.1) st_field st_extension st_schur st_group st_onto st_clifford st_onSums st_obstruction, products⟩
