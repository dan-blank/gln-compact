import Functoriality.SmallRank.RealGroups.ArchimedeanWhittaker.WhittakerFamilies
import Functoriality.SmallRank.RealGroups.ArchimedeanWhittaker.MatrixCoefficients
import Functoriality.SmallRank.LFunctions.ShiftedNonvanishing.Main
namespace ArchimedeanWhittakerTheory
theorem wFam : EntireWhittakerFamily := entireWhittakerFamily_of_sectionCoefficientVector Coef.coefI
theorem mb : TensorProductLocalParameters.StrongMultiplicityOnePair := mb' wFam gx
theorem mbX : MbX := mbX' wFam gx
theorem cm_exact_gamma_product : TotallyRealFunctoriality.MbX := cm_exact_gamma_product_of_general mbX
theorem weakTensorInfinitesimalCharacter_holds (I : AutomorphicTensorProduct.In) : WeakTensorInfinitesimalCharacter := weakTensorCharacterOfGammaFactors_holds I mb
end ArchimedeanWhittakerTheory
