import Mathlib
import AnabelianGeometry.Foundations.Curves.LogarithmicForms.Reduction
import AnabelianGeometry.Foundations.Valuations.FrobeniusExistence.FiniteExtensions
import AnabelianGeometry.Foundations.Valuations.FrobeniusExistence.Main

namespace PadicSections
namespace G

theorem blockH_holds : BlockH :=
  partnerPlaceProperties_of_inertiaTransfer (cN4Bridge_of_frob frobeniusExistsAtValuationRing_holds)

end G
end PadicSections
