import Functoriality.SmallRank.AutomorphicForms.SatoTate.Main
import Functoriality.SmallRank.EllipticCurves.GaloisImage.Main
import Functoriality.SmallRank.EllipticCurves.ComplexMultiplication.Criterion
import Functoriality.SmallRank.EllipticCurves.TotallyRealModularity.TwistAndSplitting
import Functoriality.SmallRank.EllipticCurves.RealJInvariant.QuadraticTwist
import Functoriality.SmallRank.EllipticCurves.RealJInvariant.AutomorphicInduction
import Functoriality.SmallRank.EllipticCurves.RealJInvariant.Modularity
import Functoriality.SmallRank.EllipticCurves.TotallyRealModularity.GenusTwoCharacterSums
import Functoriality.SmallRank.GaloisRepresentations.Patching.DecompositionClauses
import Functoriality.SmallRank.AutomorphicForms.PrimeRankBaseChange.SingleMember
import Functoriality.SmallRank.AutomorphicForms.JacquetLanglands.Main
section
namespace TotallyRealModularity
theorem setup : Setup := EllipticTateModule.setup_coh LocalLanglandsCorrespondence.Top.coh
variable (L : Lift2)
include L
theorem main_of : Main := final ⟨setup, L⟩
end TotallyRealModularity
end
section
namespace TotallyRealModularity
theorem lift2_of_supercuspidal_of_steinberg (h : HilbertGaloisRepresentation.A.GaloisRepSupercuspidalPlace) (h' : HilbertGaloisRepresentation.A.GaloisRepSteinbergPlace) : Lift2 :=
  RankTwoModularityLifting.lift2 ⟨QuaternionJacquetLanglands.gj, QuaternionJacquetLanglands.ji, HilbertGaloisRepresentation.A.M.auxiliaryStatements_hold, HilbertGaloisRepresentation.A.M.notDet, HilbertGaloisRepresentation.A.M.galU QuaternionJacquetLanglands.gj QuaternionJacquetLanglands.ji h, HilbertGaloisRepresentation.A.M.crisU h'⟩
end TotallyRealModularity
end
