import Functoriality.SmallRank.RealGroups.ArchimedeanTemperedness.Statement
import Functoriality.SmallRank.RealGroups.JacquetIntegrals.HeightIntegrability
import Functoriality.SmallRank.RealGroups.ArchimedeanWhittaker.WhittakerInjectivity
import Functoriality.SmallRank.RealGroups.ArchimedeanTemperedness.HeckeInfinityType
import Functoriality.SmallRank.RealGroups.JacquetIntegrals.Injectivity
import Functoriality.SmallRank.RealGroups.JacquetIntegrals.ArchimedeanHeight
import Functoriality.SmallRank.RealGroups.ArchimedeanWhittaker.Defs
import Functoriality.SmallRank.RealGroups.ArchimedeanWhittaker.Assembly
import Functoriality.SmallRank.RealGroups.ArchimedeanTemperedness.GammaFactorProducts
import Functoriality.SmallRank.RealGroups.ArchimedeanTemperedness.PoleContradiction
import Functoriality.SmallRank.LFunctions.RankinSelberg.Main
import Functoriality.SmallRank.LFunctions.GodementJacquet.ExactConstant
import Functoriality.SmallRank.LFunctions.RankinSelbergPoles.ArchimedeanWhittaker
import Functoriality.SmallRank.LFunctions.RankinSelbergGeneric.FinitePlaces
import Functoriality.SmallRank.AutomorphicForms.BorelEisenstein.BruhatDecomposition
import Functoriality.SmallRank.Statements.CMFields.QuadraticSteps
import Functoriality.SmallRank.LFunctions.RankinSelberg.ArchimedeanTheorems
namespace ArchimedeanWhittakerTheory
theorem wFam' (p : PrincipalSeriesKirillovFaithful) (c : SectionCoefficientVector) : EntireWhittakerFamily := ArchimedeanHeightBounds.entireWhittakerFamilyOfKirillov_holds Ker.kerT CuspWhittakerInjectivity.injC Jac.jacquetIntegral_converges_in_cone p c flat
theorem mb' (w : EntireWhittakerFamily) (g : CommonArchimedeanIntegrals) : TensorProductLocalParameters.StrongMultiplicityOnePair := ArchimedeanWhittakerEstimates.asmM w g (uniqueness_from_density_of_infinity_types HeckeCharacterDensity.heckeInfinityTypeDensity_holds) CuspWhittakerInjectivity.hInd Jac.jacquetIntegral_converges_in_cone RankinSelbergTheory.Main.gj0
theorem mbX' (w : EntireWhittakerFamily) (g : CommonArchimedeanIntegrals) : MbX := ArchimedeanWhittakerEstimates.asmX w g (uniqueness_from_density_of_infinity_types HeckeCharacterDensity.heckeInfinityTypeDensity_holds) CuspWhittakerInjectivity.hInd Jac.jacquetIntegral_converges_in_cone RankinSelbergTheory.GodementJacquetExactConstant.exactGodementJacquetGamma_holds
theorem cm_exact_gamma_product_of_general (h : MbX) : TotallyRealFunctoriality.MbX := fun k _ n m ρ π e u l z e' u' l' z' a b hn hm => h k n m ρ π e u l z e' u' l' z' a b hn hm trivial
theorem tempered_at_infinity_of_nonvanishing (C : AutomorphicTensorProduct.Core) (M : TensorProductLocalParameters.StrongMultiplicityOnePair) (N : UnitaryWhittaker.NonVanS) : TensorProductLocalParameters.T4i :=
  TemperednessPoleOrders.tempered_at_infinity_of_gamma_factor_poles C RankinSelbergTheory.Main.ms (weakTensorCharacterOfGammaFactors_holds C.gl M) RankinSelbergTheory.PoleAnalysis.poleG2 HeckeCharacterDensity.heckeInfinityTypeDensity_holds N
end ArchimedeanWhittakerTheory
namespace ArchimedeanWhittakerTheory
theorem gx : CommonArchimedeanIntegrals := RankinSelbergTheory.Main.asmG UnitaryWhittaker.borelEisenstein_holds Jac.jacquetIntegral_converges_in_cone
theorem entireWhittakerFamily_of_sectionCoefficientVector (c : SectionCoefficientVector) : EntireWhittakerFamily := wFam' JacquetIntegralInjectivity.jacquetIntegral_injective c
end ArchimedeanWhittakerTheory
