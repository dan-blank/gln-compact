import Results.AllFields.Purity.Constituents
import Results.AllFields.Purity.ArithmeticCriterion
import Results.AllFields.Purity.UnramifiedPlaces
import Results.AllFields.Purity.MixedWeights


theorem MainClauses.ArithmeticGeometry.Purity.result : MainClauses.ArithmeticGeometry.Purity.Result :=
  have c := st_criterion st_semisimplify st_piece
  ⟨fun F _ _ => ⟨c F, st_unramified st_semisimplify st_arithmetic st_piece F⟩,
    fun a ε rec L F _ _ => ⟨st_pure a ε rec L F, st_systems c st_pure a ε rec L F, st_pieces st_piece st_pure a ε rec L F⟩⟩
