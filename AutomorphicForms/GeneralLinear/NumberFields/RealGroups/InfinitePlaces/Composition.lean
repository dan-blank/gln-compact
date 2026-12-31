import AutomorphicForms.GeneralLinear.NumberFields.RealGroups.InfinitePlaces.HarishChandraBoundSteps
import AutomorphicForms.GeneralLinear.NumberFields.Statements.Conjunction.FivePartsStatement
import AutomorphicForms.GeneralLinear.NumberFields.GaloisRepresentations.ArtinType.Main
import AutomorphicForms.GeneralLinear.NumberFields.LFunctions.RiemannHypothesis.GrandRiemannHypothesis
import AutomorphicForms.GeneralLinear.Assembly.Theorems.AllNumberFields
import AutomorphicForms.GeneralLinear.NumberFields.AutomorphicForms.Towers.Induction

open NumberField IsDedekindDomain Filter RamanujanSelberg Matrix

noncomputable section
namespace GeneralLinearForms.Link.A
open LanglandsGroupStatements GeneralLinearForms.SatakeSystemBackground GeneralLinearForms.Main.Top

def Geo : Prop := ∀ (k : Type) [Field k] [NumberField k] [IsCyclotomicExtension {4} ℚ k] (n : ℕ) (f : FormsOfAllRanks.Statement.Eigenform n k),
  3 ≤ n → FormsAsCovers.Summit.Main.Allowed f → FormsAsCovers.Close.Geometry f

def Alw : Prop := ∀ (k : Type) [Field k] [NumberField k] [IsTotallyComplex k], Module.finrank ℚ k = 2 → HalfIntegralAtInfinity k → AllAllowed k

end GeneralLinearForms.Link.A
