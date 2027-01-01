import Mathlib
import AnabelianGeometry.Foundations.FunctionFields.Places.Discrete
import AnabelianGeometry.Foundations.FunctionFields.Genus.DivisorExistence
import AnabelianGeometry.Foundations.Curves.SClassGroup.PrincipalDivisorDegree
import AnabelianGeometry.Foundations.Curves.SClassGroup.PlacesBoundedDegree

noncomputable section

namespace PadicSections
namespace G

open B

variable {ka K : Type} [Field ka] [Field K] [Algebra ka K]

theorem exists_isUnif_of_isFunField₃ (hF : IsFunField ka K) : ∀ V : HPlace ka K, ∃ t : K, IsUnif V t :=
  fun V => by
    obtain ⟨⟨t, ht, -⟩, -⟩ := PadicSections.H.placesDiscreteFiniteDegree_holds ka K hF V
    exact ⟨t, ht⟩

end G
end PadicSections
