import Functoriality.SmallRank.EllipticCurves.Conductor.SatakeTransport
import Functoriality.SmallRank.EllipticCurves.TotallyRealModularity.CasimirEigenvalue
import Functoriality.SmallRank.EllipticCurves.TotallyRealModularity.StatementComparison
import Functoriality.SmallRank.AutomorphicForms.RamanujanSelbergGL2.Converse
import Functoriality.SmallRank.PadicGroups.TemperedGL2.Main
import Functoriality.SmallRank.AutomorphicForms.ModerateGrowthGL2.Defs
import Functoriality.SmallRank.AutomorphicForms.RamanujanSelbergGL2.StatementComparison
import Functoriality.SmallRank.AutomorphicForms.ModerateGrowthGL2.BoundedAndSmooth
import Functoriality.SmallRank.AutomorphicForms.AdelicDefinitionsGL2.Main
import Functoriality.SmallRank.AutomorphicForms.CuspFormVectors.LocalHeckeOperators
import Functoriality.SmallRank.AutomorphicForms.CuspFormVectors.FiniteVectors
import Functoriality.SmallRank.Assembly.CuspForms.FunctionsAndRepresentations
import Functoriality.SmallRank.RealGroups.Capelli.KFiniteVectors
import Functoriality.SmallRank.RealGroups.Capelli.Determinant
import Functoriality.SmallRank.RealGroups.Capelli.DifferentialOperators
import Functoriality.SmallRank.RealGroups.Capelli.Eigenfunctional
import Functoriality.SmallRank.RealGroups.Capelli.SmoothFamilies
section
open scoped Classical
open NumberField IsDedekindDomain Matrix Complex
open NumberField.InfinitePlace.Completion
open RamanujanSelberg.FiniteVectorLocalAveraging (tv IsFixedByIntegralGL)
set_option linter.unusedSimpArgs false
set_option linter.unusedSectionVars false
noncomputable section
namespace TotallyRealModularity.EllipticConductor
open AutomorphicRepresentationsGL (Cusp Hecke)
namespace IntertwinerStabilizers
variable {F : Type} [Field F] [NumberField F]
theorem infA_of_mem_fin (n : ℕ) (π : Cusp F (Fin n)) : ∀ ψ ∈ π.fin, ∀ τ, RamanujanSelberg.HasInfCharProductModel τ ψ (π.inf τ) :=
  RamanujanSelberg.kFiniteVectorInfChar RamanujanSelberg.capAlg RamanujanSelberg.capCalc RamanujanSelberg.capelliOnPrincipalSeries_holds RamanujanSelberg.stdS RamanujanSelberg.smT F n π
end IntertwinerStabilizers
end TotallyRealModularity.EllipticConductor
end
end
