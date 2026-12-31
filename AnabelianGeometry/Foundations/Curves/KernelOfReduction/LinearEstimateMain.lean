import Mathlib
import AnabelianGeometry.Foundations.Curves.GoodReduction.EqualCharacteristicStatements
import AnabelianGeometry.Foundations.Curves.KernelOfReduction.DiscStatements
import AnabelianGeometry.Foundations.Curves.KernelOfReduction.RegularReduction
import AnabelianGeometry.Foundations.Curves.KernelOfReduction.RegularReductionFromUnits
import AnabelianGeometry.Foundations.Curves.KernelOfReduction.ClassRepresentation
import AnabelianGeometry.Foundations.Curves.KernelOfReduction.DiscProductStatement
import AnabelianGeometry.Foundations.Curves.KernelOfReduction.NormalisationStatement
import AnabelianGeometry.Foundations.Curves.KernelOfReduction.RankOneStatements
import AnabelianGeometry.Foundations.Curves.KernelOfReduction.LinearEstimate
import AnabelianGeometry.Foundations.Curves.KernelOfReduction.DiscLemmas
import AnabelianGeometry.Foundations.Curves.KernelOfReduction.DiscProductValuations
import AnabelianGeometry.Foundations.Curves.KernelOfReduction.Normalisation

namespace PadicSections
namespace G
namespace V

open PadicSections.V

theorem reductionKernelLinearEstimate_of_reduction (hB : CurveBasicProperties.{0}) (hPl : Api_RedPlace5G.{0}) (hUn : Api_RedUnit5G.{0})
    (hD5 : Api_Disc5G.{0}) (hDim : K.RCore0_DimRed.{0}) : ReductionKernelLinearEstAlgClosed :=
  reductionKernelLinearEstimate_of_discProducts hUn hB hD5 (optimalConstantMultiple_of_dimReduction hDim) (discProductValuations_of_parameterShift (discParameterShiftIsUniformizer_of_reduction hB hPl hUn hD5) hD5)
    (discProductNormalization_of_reductionOfUnits hUn hB)

end V
end G
end PadicSections
