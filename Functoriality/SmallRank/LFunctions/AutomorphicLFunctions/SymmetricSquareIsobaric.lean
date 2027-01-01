import Functoriality.SmallRank.LFunctions.AutomorphicLFunctions.QuadraticBaseChange
import Functoriality.SmallRank.AutomorphicForms.ModelComparison.CuspidalTransport
import Functoriality.SmallRank.Assembly.AutomorphicComparison.Assembly
import Functoriality.SmallRank.Assembly.AutomorphicComparison.LocalNonvanishing
import Functoriality.SmallRank.PadicGroups.WhittakerFunctionals.PrincipalSeries
open NumberField Filter Topology IsDedekindDomain
open scoped Classical
set_option backward.isDefEq.respectTransparency false
noncomputable section
namespace AutomorphicRepresentationsGL
open SymmetricPowerDeduction SymmetricPowerDeduction.Loc SymmetricPowerDeduction.AutomorphicData WeilDeligneTheory EulerProductAnalysis AutomorphicComparison
variable {X : GaloisHodgeTateData} {K : TotallyRealSubfield}
def projectionDatum {n : ℕ} (y : Fin n → ℂ) : Multiset ℂ :=
  (Finset.univ.sigma fun i : Fin n => Finset.Ici i).val.map fun p => y p.1 * y p.2
end AutomorphicRepresentationsGL
