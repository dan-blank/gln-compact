import AnabelianGeometry.Foundations.AbelianVarieties.ProductSections.Main
import AnabelianGeometry.Foundations.Heights.FunctionFieldHeight.Main
import AnabelianGeometry.Foundations.Curves.PolarDivisors.Main
import AnabelianGeometry.Foundations.AbelianVarieties.GeneratingCurves.Main
import AnabelianGeometry.Foundations.Assembly.ThetaFunctions.Products
import AnabelianGeometry.Foundations.Algebra.QuadraticFunctions.Vanishing
import AnabelianGeometry.Foundations.Valuations.PlaceExtension.Main
import AnabelianGeometry.Foundations.Curves.PlaceSpecialization.Extension
import AnabelianGeometry.Foundations.Curves.RationalDivisors.Difference
import AnabelianGeometry.Foundations.Curves.ConstantReduction.Main04
import AnabelianGeometry.Foundations.AbelianVarieties.BaseChange.Main
import AnabelianGeometry.Foundations.AbelianVarieties.MultiplicationByP.Main
import AnabelianGeometry.Foundations.AbelianVarieties.ThetaSectionDimension.Main
import AnabelianGeometry.Foundations.Algebra.FiniteNormalization.Main
import AnabelianGeometry.Foundations.AbelianVarieties.MultiplicationDegree.Main

namespace PadicSections
namespace G
namespace CurvesAndJacobiansMain

open ThetaVarieties Mv

theorem s5 : ZarhinThetaJacobians.S5 := PadicSections.G.ZarhinThetaJacobians.s5_of Products₂.nt Products₂.thetaProductStatement_holds quadraticProductRelation_holds Products₂.c0
theorem ht : ZarhinThetaJacobians.HeightStatement :=
  ZarhinThetaJacobians.ht_of Products₂.c0 Products₂.s0a Products₂.s0b Products₂.s0c ringHomExtendsToSpecialization_holds Products₂.dv Products₂.ps Products₂.thetaProductStatement_holds ZarhinThetaJacobians.polar_divisors_on_curves s5
theorem pp : MultiplicationByIntegerProperty := multiplicationByIntegerProperty_of_premises jacobianBaseChange_holds ht Products₂.s0a Products₂.s0b Products₂.c0 quadraticProductRelation_holds
theorem sn : JacobianBaseChangeAuxiliary :=
  theta_section_dimension_of_premises pp Products₂.s0a Products₂.s0b Products₂.s0c Products₂.s0d Products₂.s2 Products₂.s3 Products₂.cn Products₂.dv Products₂.c0
theorem dg : Mv.MultiplicationDegreeProperty := MultiplicationDegree.multiplication_degree_of_premises pp sn fN_of

end CurvesAndJacobiansMain
end G
end PadicSections
