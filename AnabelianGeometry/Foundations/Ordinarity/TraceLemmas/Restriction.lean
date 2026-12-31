import AnabelianGeometry.Foundations.Ordinarity.TraceFormula.Statements
import AnabelianGeometry.Foundations.CurvesGoodReduction.Curves.PlacesDegreeOne

universe u

namespace PadicSections
namespace O
open PadicSections.B

private lemma iter_add {M : Type*} [AddCommMonoid M] (C : M →+ M) :
    ∀ (i : ℕ) (x y : M), (⇑C)^[i] (x + y) = (⇑C)^[i] x + (⇑C)^[i] y
  | 0, x, y => rfl
  | i + 1, x, y => by
    rw [Function.iterate_succ_apply, Function.iterate_succ_apply, Function.iterate_succ_apply,
      map_add, iter_add C i]

end O
end PadicSections
