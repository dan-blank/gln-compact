import Mathlib
import AnabelianGeometry.Foundations.CurvesGoodReduction.Curves.BasicProperties
import AnabelianGeometry.Foundations.Curves.Curves.RiemannRoch.Main02
import AnabelianGeometry.Foundations.Curves.Curves.LevelVectors.LargeDegreeDimension
import AnabelianGeometry.Foundations.Curves.ExactForms.LaurentExpansion

noncomputable section

namespace PadicSections
namespace G

open PadicSections.B

variable {k F : Type} [Field k] [IsAlgClosed k] [Field F] [Algebra k F]

theorem riemannRoch_all_function_fields : PadicSections.V.RiemannRochAlgClosed.{0} := fun k F _ _ _ _ hF g hg => by
  obtain ⟨K, -, -, -, -, h⟩ := PadicSections.V.riemannRoch_form_divisor k F hF g hg
  exact ⟨K, h⟩

end G
end PadicSections

end
