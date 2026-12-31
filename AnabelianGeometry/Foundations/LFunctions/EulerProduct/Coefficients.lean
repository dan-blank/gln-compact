import AnabelianGeometry.Foundations.Statements.Places.Basic
import AnabelianGeometry.Foundations.Statements.UnitRootCharacters.OrderAtPlace
import AnabelianGeometry.Foundations.LFunctions.EulerProducts.CompleteHomogeneousSums

noncomputable section
open scoped Classical

namespace PadicSections
namespace G
namespace FunctionFieldLFunctionRoots₂

open FunctionFieldLFunctionRoots

namespace EulerProductIdeleCharacter

variable {ka K : Type} [Field ka] [Field K] [Algebra ka K]

theorem piE_prod {R : Type} [CommMonoid R] (pi : B.HPlace ka K → Kˣ) (ch : Ide ka K →* Rˣ) (E : B.HDiv ka K) :
    ch (piE pi E) = E.prod fun v z => ch (piE pi (Finsupp.single v 1)) ^ z := by
  induction E using Finsupp.induction with
  | zero => simp [piE_zero_eq_one]
  | single_add a b f ha hb ih =>
    rw [piE_add_eq_mul, map_mul, ih, piE_single_eq_zpow, map_zpow,
      Finsupp.prod_add_index' (fun _ => zpow_zero _) (fun _ _ _ => zpow_add _ _ _),
      Finsupp.prod_single_index (zpow_zero _)]

end EulerProductIdeleCharacter
end FunctionFieldLFunctionRoots₂
end G
end PadicSections
