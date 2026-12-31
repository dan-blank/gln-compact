import AnabelianGeometry.Foundations.Statements.BaseChange.IndependenceOfExtension
import AnabelianGeometry.Foundations.Assembly.BaseChange.Part01
import AnabelianGeometry.Foundations.TraceFormula.SpectralComparison.DegreeClasses
import AnabelianGeometry.Foundations.TraceFormula.SpectralComparison.EigenspaceTrace
import AnabelianGeometry.Foundations.Curves.ConstantExtension.LocalGroups
import AnabelianGeometry.Foundations.TraceFormula.SpectralComparison.Twist
import AnabelianGeometry.Foundations.TraceFormula.HeckeRelations.Relation
import AnabelianGeometry.Foundations.AutomorphicForms.CuspidalTypes.HoweTypes
import AnabelianGeometry.Foundations.AutomorphicForms.CuspidalTypes.Main
import AnabelianGeometry.Foundations.TraceFormula.SpectralComparison.SupportPart01
import AnabelianGeometry.Foundations.Curves.ConstantExtension.Basic
import AnabelianGeometry.Foundations.TraceFormula.LocalWeights.LocalCharacters
import AnabelianGeometry.Foundations.TraceFormula.SpectralComparison.SupportPart02
import AnabelianGeometry.Foundations.TraceFormula.SpectralComparison.SupportPart04
import AnabelianGeometry.Foundations.Curves.ConstantExtension.Degrees
import AnabelianGeometry.Foundations.HeckeAlgebras.HeckeKernels.Eigenvalues
import AnabelianGeometry.Foundations.Combinatorics.SubmoduleMobius.SubspaceSum
import AnabelianGeometry.Foundations.TraceFormula.SpectralComparison.SupportPart05
import AnabelianGeometry.Foundations.TraceFormula.ConstantFieldExtension.Points
import AnabelianGeometry.Foundations.TraceFormula.LocalWeights.NilpotentCase
import AnabelianGeometry.Foundations.TraceFormula.LocalWeights.CharacterOfNorm
import AnabelianGeometry.Foundations.TraceFormula.ModuleCounting.LinearFormExtension
import AnabelianGeometry.Foundations.TraceFormula.LocalWeights.PolynomialEvaluation
import AnabelianGeometry.Foundations.TraceFormula.LocalWeights.ArtinHasse
import AnabelianGeometry.Foundations.TraceFormula.LocalWeights.Homomorphism
import AnabelianGeometry.Foundations.TraceFormula.LocalWeights.Rationality
import AnabelianGeometry.Foundations.Curves.ConstantExtension.AffineRingBasis
import AnabelianGeometry.Foundations.TraceFormula.ModuleCounting.PoleBound
import AnabelianGeometry.Foundations.TraceFormula.ModuleCounting.KernelAsModuleSum
import AnabelianGeometry.Foundations.TraceFormula.SpectralComparison.TwoLegs
import AnabelianGeometry.Foundations.TraceFormula.ModuleCounting.AdelesAndModules
import AnabelianGeometry.Foundations.TraceFormula.ModuleCounting.KernelSum
import AnabelianGeometry.Foundations.TraceFormula.ModuleCounting.ColengthOne
import AnabelianGeometry.Foundations.TraceFormula.ModuleCounting.CongruenceGroup
import AnabelianGeometry.Foundations.TraceFormula.ModuleCounting.PolynomialFamilies
import AnabelianGeometry.Foundations.TraceFormula.ModuleCounting.ExtensionCoordinates
import AnabelianGeometry.Foundations.TraceFormula.ModuleCounting.Index
import AnabelianGeometry.Foundations.HeckeAlgebras.HeckeKernels.Products
import AnabelianGeometry.Foundations.TraceFormula.HeckeRelations.ConstantTermRelation
import AnabelianGeometry.Foundations.TraceFormula.HeckeRelations.WeightedSumRelation
import AnabelianGeometry.Foundations.TraceFormula.ConstantFieldExtension.RiemannRoch
import AnabelianGeometry.Foundations.AutomorphicForms.CuspidalTypes.HoweIntertwining
import AnabelianGeometry.Foundations.TraceFormula.SpectralComparison.Orthogonality
import AnabelianGeometry.Foundations.TraceFormula.LocalWeights.WeightData
import AnabelianGeometry.Foundations.TraceFormula.ConstantFieldExtension.FiniteFieldCriterion
import AnabelianGeometry.Foundations.Assembly.BaseChange.Closure
import AnabelianGeometry.Foundations.TraceFormula.SpectralSide.RestrictionOfSystems
import AnabelianGeometry.Foundations.TraceFormula.SpectralSide.Part01
import AnabelianGeometry.Foundations.Assembly.BaseChange.Lifting
namespace PadicSections.G.FunctionFieldLanglands.ConstantExtensionBaseChange
open OrbitSumCombinatorics

theorem baseChangeImplications_five_of_twist : B2.FiniteCuspDataOfLevel → B2.CuspFormTwistsAndAdjoints → Lo.ZMu → B2.G1 → B2.LocalZetaHeckeIdentity → SpectralSideImplications := fun c t z g y =>
  ⟨fun s a r e f h => spectralDegreeClasses_of_premises (kb_of_e0_he e h) s a r e f h,
    fun s d e h => ⟨spectralEigenspaceTrace_of_premises (localGroups_of_constantExtension e) (kb_of_e0_he e h) c t s d e h, spectralTwist_of_premises (kb_of_e0_he e h) t s d e h⟩, heckeRelation_of_constantTerm_of_weightedSum, howeTypes_of_howe,
    fun s i => cuspidalTypes_of_premises (spectralSupport_first_of_premises s constant_extension_holds (localGroups_of_constantExtension constant_extension_holds) (localWeightCharacters_of_premises constant_extension_holds (localGroups_of_constantExtension constant_extension_holds))) (spectralSupport_second_of_howe i)
      (selfTwistCoprimeDegree_of_premises t i constantExtension_degrees_holds (hecke_properties_of_premises z subspace_moebius_sum_holds g y) (spectralSupport_second_of_howe i)) (eigenformTypeRealization_of_howe i)⟩
theorem baseChange_statement_of_premise : FunctionFieldLFunctionRoots.WeilDifferentialExists → FreeVariableSumImplications := fun w =>
  ⟨constantExtensionPoints_of_premises, fun a k e p => localWeightNilpotent_of_characterOfNorm e (localGroups_of_constantExtension e) (localWeightCharacterOfNorm_of_premises k (linearFormExtension_of_premises k e p) p localWeightPolynomialEvaluation_holds (localWeight_of_artinHasse a) localWeightHomomorphism_holds), localWeightRationality_of_premises, affineRingBasis_of_constantExtension, pole_bound_of_constantExtension,
    fun g r e f b h p n => kernelAsModuleSum_of_premises e w f b h (spectralTwoLegs_of_premises e b h) n (adelesAndModules_of_constantExtension e)
      (kernelSum_of_colengthOne e b h (spectralTwoLegs_of_premises e b h) p (adelesAndModules_of_constantExtension e) (moduleHeckeComparison_of_adelesAndModules e (adelesAndModules_of_constantExtension e))) (moduleCountFormula_of_riemannRochDualLattice e g r (adelesAndModules_of_constantExtension e)),
    fun h k e f p a r => polynomialFamilies_of_premises e f p k (linearFormExtension_of_premises k e p) (extensionCoordinates_of_hermiteNormalForm h e a (linearFormExtension_of_premises k e p)) (moduleIndexDegree_of_constantExtension e f) r, changeOfValueField_of_premises⟩
end PadicSections.G.FunctionFieldLanglands.ConstantExtensionBaseChange
