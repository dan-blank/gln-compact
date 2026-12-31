import Mathlib
import AnabelianGeometry.Foundations.Curves.PointsReconstruction.OneLevelStatements
import AnabelianGeometry.Foundations.Curves.KummerPlaces.SimpleExtensionFunctionField
import AnabelianGeometry.Foundations.Curves.KummerPlaces.PlacesOverAndUnder
import AnabelianGeometry.Foundations.Curves.KummerPlaces.ConstantResidues
import AnabelianGeometry.Foundations.Curves.Valuations.GaloisExtensions.ArchimedeanAlgebraicExtension
import AnabelianGeometry.Foundations.Curves.Curves.ReductionOfPlaces.MinimalDivisorIsPoleDivisor
import AnabelianGeometry.Foundations.Curves.Curves.RiemannRoch.PoleDegree
import AnabelianGeometry.Foundations.Curves.FundamentalGroups.KummerTheory.OrderOfPower

namespace PadicSections
namespace G
open B

theorem zpow_injective_of_lt_one {Γ : Type} [LinearOrderedCommGroupWithZero Γ] {x : Γ} (h0 : x ≠ 0)
    (h1 : x < 1) {a b : ℤ} (h : x ^ a = x ^ b) : a = b := by
  have hp : 0 < x := zero_lt_iff.2 h0
  rcases lt_trichotomy a b with hab | hab | hab
  · have := (zpow_lt_zpow_iff_right_of_lt_one₀ hp h1).2 hab
    rw [h] at this; exact absurd this (lt_irrefl _)
  · exact hab
  · have := (zpow_lt_zpow_iff_right_of_lt_one₀ hp h1).2 hab
    rw [h] at this; exact absurd this (lt_irrefl _)

end G
end PadicSections
