import Mathlib
import AnabelianGeometry.Foundations.LFunctions.FunctionalEquation.HeckeStatements
import AnabelianGeometry.Foundations.Curves.FunctionFieldPlaces.Main
import AnabelianGeometry.Foundations.Curves.DivisorFiniteness.PlacesOfGivenDegree
import AnabelianGeometry.Foundations.ClassFieldTheory.ReciprocityTame.RadicandOrderDivisibility
import AnabelianGeometry.Foundations.ClassFieldTheory.ReciprocityGlobal.ConstantExtensionUniformizer
import AnabelianGeometry.Foundations.FundamentalGroups.AbsoluteProL.DivisorOfFunction
import AnabelianGeometry.Foundations.FundamentalGroups.FrobeniusUniqueness.FrobeniusDensity
import AnabelianGeometry.Foundations.FundamentalGroups.OpenSubgroupField.Density
import AnabelianGeometry.Foundations.FundamentalGroups.GenusZeroTame.CrossedMaps
import AnabelianGeometry.Foundations.Curves.PlacesAndDivisors.UniformizerExistence
import AnabelianGeometry.Foundations.Curves.DivisorOfNorm.NormDivisor
import AnabelianGeometry.Foundations.Valuations.ResidueFieldFinite.Main
import AnabelianGeometry.Foundations.Valuations.FundamentalIdentity.PlaceBelow

namespace PadicSections
namespace G
namespace PuncturedLineFrobeniusOrbits

open PadicSections.B PadicSections.H

theorem finite_residueField_of_isFunField {k F : Type} [Field k] [Finite k] [Field F] [Algebra k F]
    (hF : IsFunField k F) (P : HPlace k F) : Finite (IsLocalRing.ResidueField P.1) := by
  have := placeResidueFieldFinite_holds k F hF P
  have : Finite (P.ring ⧸ (P.max).comap P.ring.subtype) := Module.finite_of_finite k
  exact Finite.of_equiv _ (PlaceResidueFieldEquiv P).toEquiv

end PuncturedLineFrobeniusOrbits
end G
end PadicSections
