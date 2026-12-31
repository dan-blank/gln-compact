import Mathlib
import AnabelianGeometry.Foundations.CurvesGoodReduction.Curves.MovingLemma

noncomputable section

universe u

namespace PadicSections
namespace K

open B V

theorem valuation_uniformizer_zpow_le_iff {k F : Type u} [Field k] [Field F] [Algebra k F] (V : HPlace k F) {t : F}
    (ht : IsUnif V t) (a b : ℤ) : V.1.valuation t ^ a ≤ V.1.valuation t ^ b ↔ b ≤ a :=
  zpow_le_zpow_iff_right_of_lt_one₀ (zero_lt_iff.2 (Voc_unif_ne_zero V ht)) ht.1

end K
end PadicSections
