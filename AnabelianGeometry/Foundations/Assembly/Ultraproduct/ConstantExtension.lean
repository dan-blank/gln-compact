import Mathlib
import AnabelianGeometry.Foundations.Curves.ConstantExtension.CountableModel
import AnabelianGeometry.Foundations.Curves.ConstantExtension.PlaceExtension
import AnabelianGeometry.Foundations.Curves.ConstantExtension.LinearDisjointness
import AnabelianGeometry.Foundations.Curves.ConstantExtension.RiemannRochDimension
import AnabelianGeometry.Foundations.Curves.ConstantExtension.TransitivityOnPlaces
import AnabelianGeometry.Foundations.Curves.ConstantExtension.InvariantDivisorClasses

noncomputable section

namespace PadicSections
namespace G
namespace UltralimitFunctionField

variable (k1 KK F1 F : Type) [Field k1] [Field KK] [Field F1] [Field F]
  [Algebra k1 KK] [Algebra k1 F1] [Algebra KK F] [Algebra F1 F] [Algebra k1 F]
  [IsScalarTower k1 KK F] [IsScalarTower k1 F1 F]

theorem constantExtension_one_holds : C1 k1 KK F1 F := fun hM =>
  place_extension_of_linearDisjoint (k1 := k1) (KK := KK) (F1 := F1) (F := F)
    (fun ι b hb => linearIndependent_algebraMap_model hM ι b hb) hM

end UltralimitFunctionField
end G
end PadicSections
