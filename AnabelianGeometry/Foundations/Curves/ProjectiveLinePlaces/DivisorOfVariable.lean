import Mathlib
import AnabelianGeometry.Foundations.Curves.ProjectiveLinePlaces.PlacesOffCusps
import AnabelianGeometry.Foundations.FundamentalGroups.KummerCharacters.InertiaGeneratorLemmas

noncomputable section

namespace PadicSections
namespace G
namespace HR
namespace CoordinateDivisorAndNorm

open B

section Div

variable {k : Type} [Field k]

theorem unif_eq {F : Type} [Field F] [Algebra k F] {V : HPlace k F} {t t' : F} (ht : IsUnif V t)
    (ht' : IsUnif V t') : V.1.valuation t = V.1.valuation t' :=
  le_antisymm (ht'.2 t ht.1) (ht.2 t' ht'.1)

end Div

end CoordinateDivisorAndNorm
end HR
end G
end PadicSections
