import Results.Clauses.AutomorphicForms.Newforms.Assembly
import Results.Clauses.AutomorphicForms.Newforms.LevelArtinConductor
import Results.Clauses.AutomorphicForms.Newforms.DualParameters
import AutomorphicForms.GeneralLinear.NumberFields.Statements.Complements.Theorem
import GaussianModel.RankTwo.CombinedTheorems


theorem MainClauses.ArithmeticGeometry.newforms : MainClauses.ArithmeticGeometry.Newform.LocalGlobal :=
  MainClauses.ArithmeticGeometry.Newform.glue (Collection.Top.langlandsGroup.2.1.imp fun _ => And.left) (GeneralLinearForms.MainStatements₂.theorem_and_complements_of_transfers Collection.Top.transfers).2.free.classical
    ((GeneralLinearForms.MainStatements₂.theorem_and_complements_of_transfers Collection.Top.transfers).1.fields ℚ) MainClauses.ArithmeticGeometry.Newform.s_level MainClauses.ArithmeticGeometry.Newform.s_dual
