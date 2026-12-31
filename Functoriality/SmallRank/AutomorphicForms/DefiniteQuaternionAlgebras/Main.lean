import Functoriality.SmallRank.AutomorphicForms.DefiniteQuaternionAlgebras.SkolemNoether
import Functoriality.SmallRank.Statements.JacquetLanglands.Correspondence
import Functoriality.SmallRank.AutomorphicForms.DefiniteQuaternionAlgebras.ClassSet
import Functoriality.SmallRank.AutomorphicForms.DefiniteQuaternionAlgebras.LatticeCocompactness
import Functoriality.SmallRank.AutomorphicForms.DefiniteQuaternionAlgebras.OneDimensionalConstituents
import Functoriality.SmallRank.AutomorphicForms.DefiniteQuaternionAlgebras.CMEmbeddings
import Functoriality.SmallRank.AutomorphicForms.DefiniteQuaternionAlgebras.StrongApproximation
namespace QuaternionJacquetLanglands.U
theorem alg : Alg := QuaternionJacquetLanglands.alg
theorem wa : QuaternionWeakApproximation₂ := QuaternionJacquetLanglands.wa alg
theorem additiveStrongApproximation_holds₃ : AdditiveStrongApproximation := QuaternionJacquetLanglands.additiveStrongApproximation_holds₂
theorem cls : Cls := QuaternionJacquetLanglands.cls alg
theorem quaternion_lattice_cocompact : QuaternionUnitsCocompactLattice := QuaternionJacquetLanglands.quaternion_lattice_cocompact_of_classFinite alg cls
theorem mean : Mean := QuaternionJacquetLanglands.mean quaternion_lattice_cocompact
theorem ss : FormsAdmissibleSemisimple := QuaternionJacquetLanglands.ss alg cls mean
theorem emb : CMExtensionsEmbedInQuaternion := QuaternionJacquetLanglands.emb alg
theorem exQ : ExQ := QuaternionJacquetLanglands.exQ
theorem sa : NormOneStrongApproximation := QuaternionJacquetLanglands.sa alg wa cls additiveStrongApproximation_holds₃ emb
theorem one : One := QuaternionJacquetLanglands.one alg cls ss emb sa
end QuaternionJacquetLanglands.U
