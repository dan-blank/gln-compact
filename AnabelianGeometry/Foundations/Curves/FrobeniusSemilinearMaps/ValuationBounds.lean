import Mathlib
import AnabelianGeometry.Foundations.Curves.FrobeniusSemilinearMaps.LocalExponentExistence

noncomputable section

namespace PadicSections
namespace G
namespace DiscretePlaceValuationBounds

open InverseFrobeniusLinearOrders

variable {F : Type} [Field F] (v : ValuationSubring F)

variable {t : F} (ht : OrdOne v t) (h0 : v.valuation t ≠ 0)
include ht h0

theorem valuation_zpow_le_zpow_iff (a b : ℤ) : v.valuation t ^ a ≤ v.valuation t ^ b ↔ b ≤ a :=
  zpow_le_zpow_iff_right_of_lt_one₀ (zero_lt_iff.2 h0) ht.1

theorem valuation_zpow_injective₂ {a b : ℤ} (h : v.valuation t ^ a = v.valuation t ^ b) : a = b :=
  le_antisymm ((valuation_zpow_le_zpow_iff v ht h0 b a).1 h.ge) ((valuation_zpow_le_zpow_iff v ht h0 a b).1 h.le)

end DiscretePlaceValuationBounds
end G
end PadicSections
