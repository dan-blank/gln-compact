import AutomorphicForms.GeneralLinear.NumberFields.Statements.Parts.TransfersStatement
import AutomorphicForms.GeneralLinear.NumberFields.Assembly.Frames.BaseChangeFrame
import AutomorphicForms.GeneralLinear.NumberFields.AutomorphicForms.Towers.Defs
import AutomorphicForms.GeneralLinear.NumberFields.AutomorphicForms.Towers.Statement
import AutomorphicForms.GeneralLinear.NumberFields.AutomorphicForms.Towers.Induction
import AutomorphicForms.GeneralLinear.Assembly.Theorems.RationalField
import AutomorphicForms.GeneralLinear.Assembly.Towers.DirichletMeans
import AutomorphicForms.GeneralLinear.Assembly.Towers.DegreeOnePlaces
import AutomorphicForms.GeneralLinear.Assembly.Towers.IdeleClassCharacters
import AutomorphicForms.GeneralLinear.Assembly.Towers.CuspidalSums
import AutomorphicForms.GeneralLinear.Assembly.Towers.InducedMeans
import AutomorphicForms.GeneralLinear.Assembly.Towers.DistinctTwists
import AutomorphicForms.GeneralLinear.Assembly.Towers.Averaging
import AutomorphicForms.GeneralLinear.Assembly.Towers.FundamentalUnits
import AutomorphicForms.GeneralLinear.Assembly.Towers.Family
import AutomorphicForms.GeneralLinear.Assembly.Towers.PowerSums
import AutomorphicForms.GeneralLinear.Assembly.Towers.Uniqueness
import AutomorphicForms.GeneralLinear.Assembly.Towers.GaloisConjugates
import AutomorphicForms.GeneralLinear.Assembly.Towers.Matching
import AutomorphicForms.GeneralLinear.Assembly.Towers.WeakTransfers
import AutomorphicForms.GeneralLinear.Assembly.Towers.Decomposition
import AutomorphicForms.GeneralLinear.Assembly.Towers.Adjoint
import AutomorphicForms.GeneralLinear.Assembly.Towers.AbelMeans
import AutomorphicForms.GeneralLinear.Assembly.Towers.SplitPlaces
import AutomorphicForms.GeneralLinear.Assembly.Towers.RationalRepresentations
import AutomorphicForms.GeneralLinear.Assembly.Towers.RootProducts
import AutomorphicForms.GeneralLinear.Assembly.Towers.Eigenforms
import AutomorphicForms.GeneralLinear.Assembly.Towers.GaussianField
import AutomorphicForms.GeneralLinear.Assembly.Towers.Conclusion
import AutomorphicForms.GeneralLinear.NumberFields.AutomorphicForms.Towers.LiftStatement
import AutomorphicForms.GeneralLinear.Assembly.Lifts.Automorphy
import AutomorphicForms.GeneralLinear.NumberFields.LFunctions.RiemannHypothesis.GrandRiemannHypothesis
import AutomorphicForms.GeneralLinear.Assembly.Theorems.AllNumberFields
import AutomorphicForms.GeneralLinear.NumberFields.AutomorphicForms.InfinitePlaces.FromEveryForm
import AutomorphicForms.GeneralLinear.NumberFields.LFunctions.RiemannHypothesis.CriticalLineZeros
import AutomorphicForms.GeneralLinear.BridgeTransfers.WeakTransfers

namespace GeneralLinearForms.Link

theorem seamedBare : ConsequencesOfTransfers := fun t =>
  have ⟨p, w⟩ := AdelicTransferComparison.toBoth t
  have h := GeneralLinearForms.main.2.2.2.1 p w
  ⟨h.1, fun K _ _ => ⟨(h.2 K).1, (h.2 K).2.1, (lineTransfers p w K).1, (lineTransfers p w K).2, (h.2 K).2.2.2⟩⟩

end GeneralLinearForms.Link
