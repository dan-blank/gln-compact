import AutomorphicForms.GeneralLinear.NumberFields.RealGroups.InfinitePlaces.HarishChandraBoundSteps
import AutomorphicForms.GeneralLinear.NumberFields.Statements.Conjunction.FivePartsStatement
import AutomorphicForms.GeneralLinear.NumberFields.Assembly.Frames.BaseChangeFrame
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
import AutomorphicForms.GeneralLinear.Assembly.Lifts.Automorphy
import AutomorphicForms.GeneralLinear.NumberFields.GaloisRepresentations.ArtinType.Main
import AutomorphicForms.GeneralLinear.NumberFields.LFunctions.RiemannHypothesis.GrandRiemannHypothesis
import AutomorphicForms.GeneralLinear.Assembly.Theorems.AllNumberFields

open NumberField IsDedekindDomain Filter RamanujanSelberg Matrix

noncomputable section
namespace GeneralLinearForms.Link.A
open LanglandsGroupStatements GeneralLinearForms.SatakeSystemBackground GeneralLinearForms.Main.Top

def Geo : Prop := ∀ (k : Type) [Field k] [NumberField k] [IsCyclotomicExtension {4} ℚ k] (n : ℕ) (f : FormsOfAllRanks.Statement.Eigenform n k),
  3 ≤ n → FormsAsCovers.Summit.Main.Allowed f → FormsAsCovers.Close.Geometry f

def Alw : Prop := ∀ (k : Type) [Field k] [NumberField k] [IsTotallyComplex k], Module.finrank ℚ k = 2 → HalfIntegralAtInfinity k → AllAllowed k

end GeneralLinearForms.Link.A
