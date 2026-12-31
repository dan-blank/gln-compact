import Results.AllFields.WeightFiltration.Assembly
import Results.AllFields.Constituents.CharacterBounds
import Results.AllFields.Constituents.BoundsOverNumberField
import Results.AllFields.Constituents.BrauerNesbitt
import Results.AllFields.Constituents.Main
import Results.AllFields.Constituents.HodgeTateSubquotients
import Results.AllFields.OpenVarieties.Models
import Results.AllFields.Constituents.CuspForms
import Results.AllFields.WeightFiltration.NumberFields
import Results.AllFields.OpenVarieties.CohomologyLaws


open MainClauses.ArithmeticGeometry.Mixed

namespace MainClauses.ArithmeticGeometry.FiniteType

theorem result : Result := fun F _ _ => ⟨words move Base.compact F, fun a ε rec L =>
  have w := weightFiltration move Base.all Base.cont (gr filt) Base.strict Base.cls Base.unramified F a ε rec L
  ⟨w, constituents characters (boundOver move (bound Base.spaces Base.devissage (smooth Proper.modification) pd)) (parts characters hodge) F
    (fun X f U h ℓ _ i => (w X f U h).elim fun _ s => (s ℓ i).1) a ε rec L⟩⟩

end MainClauses.ArithmeticGeometry.FiniteType
