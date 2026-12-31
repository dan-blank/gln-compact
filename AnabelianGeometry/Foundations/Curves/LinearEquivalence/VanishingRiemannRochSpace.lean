import Mathlib
import AnabelianGeometry.Foundations.Curves.LinearEquivalence.Statements
import AnabelianGeometry.Foundations.CurvesGoodReduction.Curves.BasicProperties
import AnabelianGeometry.Foundations.CurvesGoodReduction.KernelOfReduction.RiemannRochSpaces
import AnabelianGeometry.Foundations.Curves.LinearEquivalence.Degree

namespace PadicSections
namespace G

open B

section
variable {k F : Type} [Field k] [Field F] [Algebra k F]

theorem deg_eq_sum_of_place_deg_one₄ (h1 : ∀ V : HPlace k F, V.deg = 1) (D : HDiv k F) :
    HDiv.deg D = ∑ V ∈ D.support, D V := by
  unfold HDiv.deg Finsupp.sum
  simp [h1]

theorem deg_nonneg_of_effective (h1 : ∀ V : HPlace k F, V.deg = 1) {D : HDiv k F} (hD : 0 ≤ D) :
    0 ≤ HDiv.deg D := by
  rw [deg_eq_sum_of_place_deg_one₄ h1]
  exact Finset.sum_nonneg fun V _ => hD V

end


end G
end PadicSections
