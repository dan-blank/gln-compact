import Mathlib
import AnabelianGeometry.Foundations.Curves.FrobeniusSemilinearMaps.DecompositionRestriction
import AnabelianGeometry.Foundations.Valuations.FrobeniusBasis.InverseFrobeniusLinearMaps
import AnabelianGeometry.Foundations.Curves.FrobeniusSemilinearMaps.UnitCoefficientStatement
import AnabelianGeometry.Foundations.WildCovers.BasePoints.Uniformizer
import AnabelianGeometry.Foundations.Valuations.ConstantExtensionPlaces.FrobeniusCongruence
import AnabelianGeometry.Foundations.FinitenessOfRationalPoints.DivisorClasses.DegreeZeroClasses
import AnabelianGeometry.Foundations.Curves.PlaceCount.ResidueDegrees
import AnabelianGeometry.Foundations.FundamentalGroups.Sections.Semi

noncomputable section

namespace PadicSections
namespace G
namespace KappaExistenceDiscretePlaces

open InverseFrobeniusLinearOrders B

theorem disc {k L : Type} [Field k] [Field L] [Algebra k L] (hL : IsFunField k L) (P : HPlace k L)
    {t : L} (ht : IsUnif P t) : ∀ c : L, c ≠ 0 → ∃ m : ℤ, P.1.valuation c = (P.1.valuation t) ^ m := by
  have hin : ∀ c : L, c ∈ P.1 → c ≠ 0 → ∃ m : ℤ, P.1.valuation c = (P.1.valuation t) ^ m := by
    intro c hc hc0
    obtain ⟨m, u, hu, hu', rfl⟩ := exists_unit_mul_unif_pow hL P ht c hc hc0
    refine ⟨m, ?_⟩
    have hu1 : P.1.valuation u = 1 := by
      have a1 := (P.1.valuation_le_one_iff u).2 hu
      have a2 := (P.1.valuation_le_one_iff u⁻¹).2 hu'
      rw [map_inv₀] at a2
      have hu0 : P.1.valuation u ≠ 0 := by
        intro h; rw [h, inv_zero] at a2
        have : u ≠ 0 := by
          intro hz; rw [hz, zero_mul] at hc0; exact hc0 rfl
        exact this ((map_eq_zero _).1 h)
      exact le_antisymm a1 ((inv_le_one₀ (zero_lt_iff.2 hu0)).1 a2)
    rw [map_mul, hu1, one_mul, map_pow, zpow_natCast]
  intro c hc0
  by_cases hc : c ∈ P.1
  · exact hin c hc hc0
  · have hci : c⁻¹ ∈ P.1 := (P.1.mem_or_inv_mem c).resolve_left hc
    obtain ⟨m, hm⟩ := hin c⁻¹ hci (inv_ne_zero hc0)
    refine ⟨-m, ?_⟩
    rw [map_inv₀] at hm
    rw [zpow_neg, ← hm, inv_inv]

end KappaExistenceDiscretePlaces

end G
end PadicSections
