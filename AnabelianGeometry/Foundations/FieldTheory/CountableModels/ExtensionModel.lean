import Mathlib
import AnabelianGeometry.Foundations.FieldTheory.ConstantExtension.Models
import AnabelianGeometry.Foundations.FieldTheory.Ultraproduct.Defs
import AnabelianGeometry.Foundations.FundamentalGroups.GenericTower.Defs
import AnabelianGeometry.Foundations.FundamentalGroups.Descent.FiniteData
import AnabelianGeometry.Foundations.Assembly.FiniteClasses.AbstractFrame
import AnabelianGeometry.Foundations.CurvesGoodReduction.Curves.BasicProperties
import AnabelianGeometry.Foundations.Curves.FunctionDegree.DivisorDegree
import AnabelianGeometry.Foundations.Curves.FunctionDegree.PoleDivisorDegree
import AnabelianGeometry.Foundations.Curves.FunctionFibres.Divisors
import AnabelianGeometry.Foundations.Curves.UltraproductRiemannRoch.ValuationLemmas
import AnabelianGeometry.Foundations.LFunctions.CharacterSumVanishing.RiemannRoch
import AnabelianGeometry.Foundations.Curves.UltraproductGenus.DivisorSums
import AnabelianGeometry.Foundations.Curves.UltraproductGenus.PlaceDegree
import AnabelianGeometry.Foundations.Curves.DifferentialForms.SimplePole
import AnabelianGeometry.Foundations.Curves.UltraproductGenus.RiemannRochHypotheses
import AnabelianGeometry.Foundations.Curves.GenusConstantExtension.NoPolesConstant
import AnabelianGeometry.Foundations.Curves.UltraproductPicard.DivisorLemmas
import AnabelianGeometry.Foundations.OrdinaryCovers.CartierOperator.Implications
import AnabelianGeometry.Foundations.OrdinaryCovers.CartierValuations.DecompositionUniqueness
import AnabelianGeometry.Foundations.OrdinaryCovers.CartierValuations.Minimum
import AnabelianGeometry.Foundations.OrdinaryCovers.CartierOperator.FrobeniusCharacterisation
import AnabelianGeometry.Foundations.OrdinaryCovers.CartierOperator.FrobeniusIntegralDerivative
import AnabelianGeometry.Foundations.OrdinaryCovers.CartierOperator.FrobeniusUniformizerDifferential
import AnabelianGeometry.Foundations.OrdinaryCovers.CartierOperator.Hypotheses
import AnabelianGeometry.Foundations.Ordinarity.FunctionFields.UniformizerNotPower
import AnabelianGeometry.Foundations.Ordinarity.FunctionFields.FrobeniusIndependence
import AnabelianGeometry.Foundations.Ordinarity.FunctionFields.FrobeniusBasis
import AnabelianGeometry.Foundations.Ordinarity.FunctionFields.DiscreteOfBound
import AnabelianGeometry.Foundations.Ordinarity.FunctionFields.ValueGroupCosets
import AnabelianGeometry.Foundations.Ordinarity.FunctionFields.FiniteOverAdjoin
import AnabelianGeometry.Foundations.Ordinarity.FunctionFields.FrobeniusRank
import AnabelianGeometry.Foundations.Curves.Curves.PicardTorsionFiniteField.Main
import AnabelianGeometry.Foundations.FinitenessOfRationalPoints.FieldTransport.FunctionField

noncomputable section

namespace PadicSections
namespace G
namespace FiniteExtensionModel

open IntermediateField B

variable {k1 K L1 L A E1 : Type} [Field k1] [Field K] [Field L1] [Field L] [Field A] [Field E1]
  [Algebra k1 K] [Algebra k1 L1] [Algebra L1 L] [Algebra k1 L] [Algebra K L]
  [IsScalarTower k1 K L] [IsScalarTower k1 L1 L] [Algebra L A] [Algebra L1 E1]
  [FiniteDimensional L1 E1]

def jE (j : E1 →+* A) : E1 →+* adjoin L (Set.range j) :=
  j.codRestrict (adjoin L (Set.range j)).toSubfield fun y => subset_adjoin L _ ⟨y, rfl⟩

@[simp] theorem coe_extensionModelEmbedding (j : E1 →+* A) (y : E1) : ((jE (L := L) j y : adjoin L (Set.range j)) : A) = j y := rfl

end FiniteExtensionModel
end G
end PadicSections
