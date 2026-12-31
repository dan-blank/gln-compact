import AnabelianGeometry.Foundations.Curves.Valuations.GaloisExtensions.DecompositionFieldValues
import AnabelianGeometry.Foundations.Curves.Valuations.GaloisExtensions.ArchimedeanAlgebraicExtension
import AnabelianGeometry.Foundations.Curves.FundamentalGroups.MaximalProPExtension.SimpleTransitivity
import AnabelianGeometry.Foundations.Curves.Curves.HyperellipticPlaces.Statements

noncomputable section

namespace PadicSections
namespace K
namespace S3ValI

open Polynomial

theorem unif (hU : HyperellipticUniformizers.{0}) (hP : PlaceAtSomeChartPoint.{0}) {Om F : Type} [Field Om] [IsAlgClosed Om]
    [Field F] [Algebra Om F] {f : Om[X]} {g : ℕ} (C : KCurve Om F f) (hs : KSmooth f g)
    (V : B.HPlace Om F) : ∃ t, B.IsUnif V t := by
  obtain ⟨h1, h2, h3, h4⟩ := hU Om F f g C hs V
  rcases hP Om F f g C hs V with ⟨a, b, hab⟩ | ⟨w, hw⟩
  · by_cases hb : b = 0
    · subst hb; exact ⟨_, h2 a hab⟩
    · exact ⟨_, h1 a b hab hb⟩
  · by_cases hw0 : w = 0
    · subst hw0; exact ⟨_, h4 hw⟩
    · exact ⟨_, h3 w hw hw0⟩

end S3ValI

end K
end PadicSections

end
