import Functoriality.SmallRank.AutomorphicForms.JacquetLanglands.TraceIdentity
import Functoriality.SmallRank.AutomorphicForms.PrimeRankBaseChange.SingleMember
import Functoriality.SmallRank.Assembly.RamanujanSelbergGL2.Main
import Functoriality.SmallRank.GaloisRepresentations.ShimuraCurve.Main
import Functoriality.SmallRank.ModuliSpaces.TwistedShimuraVariety.PELDatum
import Functoriality.SmallRank.ModuliSpaces.TwistedShimuraVariety.OrdinaryFixedPoints
import Functoriality.SmallRank.ModuliSpaces.TwistedShimuraVariety.ConstantTerm
import Functoriality.SmallRank.ModuliSpaces.TwistedShimuraVariety.TwistedForm
import Functoriality.SmallRank.ModuliSpaces.TwistedShimuraVariety.ActionOnTriples
import Functoriality.SmallRank.TraceFormula.QuaternionComparison.TorusElement
import Functoriality.SmallRank.TraceFormula.QuaternionComparison.LocalSplittings
import Functoriality.SmallRank.TraceFormula.QuaternionComparison.LocalQuadraticNorms
import Functoriality.SmallRank.TraceFormula.QuaternionComparison.QuadraticEmbeddings
import Functoriality.SmallRank.GaloisRepresentations.HilbertBaseChange.StrongApproximation
import Functoriality.SmallRank.LFunctions.RankinSelbergData.NonvanishingRightOfHalf
import Functoriality.SmallRank.AutomorphicForms.ModerateGrowthGL2.LatticeCuspMeans
import Functoriality.SmallRank.GaloisRepresentations.HilbertModularForms.FrobeniusApproximation
import Functoriality.SmallRank.PadicGroups.LocalLanglands.MainTheorems
section
namespace QuaternionJacquetLanglands
theorem gj : QuaternionToGL2Transfer := Z.gjG GT.main
theorem ji : GL2ToQuaternionTransfer := Z.jiG GT.main
end QuaternionJacquetLanglands
end
section
namespace HilbertGaloisRepresentation.D
theorem soft : TwistedShimuraCohomology.StSoft := fun k E₀ _ _ B _ _ _ _ _ N _ C S h => ⟨TwistedShimuraCohomology.TwistedSimilitudeGroup.tg, TwistedShimuraCohomology.TwistedSimilitudeGroup.t2,
  fun w ψ hw => TwistedShimuraCohomology.TwistedSimilitudeGroup.splitW w ψ hw, fun w a hs ha => TwistedShimuraCohomology.TwistedSimilitudeGroup.exists_unique_isTwistedOppositeCentral h.base w a hs ha,
  fun K hKo hKc K' hKo' hKc' => TwistedShimuraCohomology.TwistedSimilitudeGroup.good h K K' hKo hKc hKo' hKc'⟩
theorem geo (h : _root_.UnitarySimilitudeShimura.HasCoh) (sv : TwistedShimuraCohomology.ShVar) : Geo :=
  ⟨h, sv, TwistedShimuraCohomology.stA, soft, TwistedShimuraCohomology.fixedPointsViaConstantTerm_of soft, TwistedShimuraCohomology.LocalRootEigenvalues.eig, TwistedShimuraCohomology.LocalRootEigenvalues.root, TwistedShimuraCohomology.LocalRootEigenvalues.loc soft⟩
theorem g1 (h : _root_.UnitarySimilitudeShimura.HasCoh) (sv : TwistedShimuraCohomology.ShVar) : A.GaloisRepSupercuspidalPlace ∧ A.GaloisRepSteinbergPlace :=
  g1_of (geo h sv) (A.adelicUnitaryGroupFacts_of_strongApproximation QuaternionJacquetLanglands.U.hil QuaternionJacquetLanglands.U.uSoft QuaternionJacquetLanglands.U.uRes QuaternionJacquetLanglands.U.uSpan QuaternionJacquetLanglands.U.sa) BaseChangeAndInduction.Main.localJacquetLanglandsTransfer_holds
    (mIff QuaternionJacquetLanglands.U.alg nrm2 matchedCentralizerProperties_holds) (quaternionAlgebraExists_of_parameters_of_embedding exists_quaternion_parameters arEmb)
end HilbertGaloisRepresentation.D
end
section
namespace HilbertGaloisRepresentation
theorem galU_of_shimuraVariety (sv : TwistedShimuraCohomology.ShVar) : A.UnitaryGaloisCompatibilityAwayFromL := A.M.galU QuaternionJacquetLanglands.gj QuaternionJacquetLanglands.ji (D.g1 LocalLanglandsCorrespondence.Top.coh sv).1
end HilbertGaloisRepresentation
end
