import Mathlib
import AnabelianGeometry.Foundations.FundamentalGroups.GenusZero.NumberFieldInstance
import AnabelianGeometry.Foundations.NumberFields.FrobeniusDensity.FiniteResidueField
import AnabelianGeometry.Foundations.Valuations.Approximation.ValuationSubrings
import AnabelianGeometry.Foundations.FieldTheory.FixedSeparatingElement.IntegralResidues

noncomputable section

namespace PadicSections
namespace G

open GenusZeroSpecialisation HR

namespace GenusZeroGoodPlace

private theorem mem_of_pow {F : Type} [Field F] (v : ValuationSubring F) {x : F} {N : ℕ}
    (hN : N ≠ 0) (h : x ^ N = 1) : x ∈ v := by
  rw [← v.valuation_le_one_iff]
  by_contra hx0
  have hx := lt_of_not_ge hx0
  have h1 := one_lt_pow₀ hx hN
  rw [← map_pow, h, map_one] at h1
  exact lt_irrefl _ h1

end GenusZeroGoodPlace

end G
end PadicSections
