import Functoriality.SmallRank.LFunctions.DedekindConjecture.LocalStatements
import Functoriality.SmallRank.Adeles.ThetaSums.MirabolicUnfolding
import Functoriality.SmallRank.AutomorphicForms.SmoothCuspForms.RapidDecay
import Functoriality.SmallRank.LFunctions.RankinSelbergGeneric.DualIntegral
import Functoriality.SmallRank.LFunctions.RankinSelbergGL2.MaassMeanValue
import Functoriality.SmallRank.Adeles.GeneralLinearGroup.Basic
import Functoriality.SmallRank.AutomorphicForms.CuspidalSpectrum.Main
import Functoriality.SmallRank.AutomorphicForms.CuspidalSpectrum.SiegelSets
import Functoriality.SmallRank.RealGroups.GodementSections.QuotientMeasures
import Functoriality.SmallRank.RealGroups.GodementSections.IwasawaCoordinates
import Functoriality.SmallRank.RealGroups.GodementSections.JacquetIntegral
import Functoriality.SmallRank.RealGroups.UnitaryExponents.SchurTest
import Functoriality.SmallRank.RealGroups.JacquetIntegrals.Injectivity
import Functoriality.SmallRank.LFunctions.MirabolicIntegrals.MirabolicSubgroup
import Functoriality.SmallRank.AutomorphicForms.QuadraticInduction.HeckeLFunction
import Functoriality.SmallRank.AutomorphicForms.QuadraticInduction.ProductRegrouping
import Functoriality.SmallRank.RealGroups.ArchimedeanWhittaker.Defs
import Functoriality.SmallRank.RealGroups.ArchimedeanTemperedness.HeckeInfinityType
import Functoriality.SmallRank.LFunctions.RankinSelberg.Main
import Functoriality.SmallRank.LFunctions.ArtinConjecture.FormalEulerProduct
import Functoriality.SmallRank.LFunctions.ArtinConjecture.IntermediateStatements
section
open NumberField Filter Topology Complex
open scoped Classical
noncomputable section
namespace DedekindConjecture.zk
open AutomorphicRepresentationsGL CharactersWithLocalConditions

def RR (k : Type) [Field k] [NumberField k] (s : ℂ) : ℂ := (∏ _w : RP k, (Gammaℝ s)⁻¹) * ∏ _w : CP k, (Gammaℂ s)⁻¹

end DedekindConjecture.zk
end
end
