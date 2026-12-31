import Mathlib
import AnabelianGeometry.Foundations.Curves.CyclicCovers.KummerLocalStatements
import AnabelianGeometry.Foundations.Curves.CyclicCovers.KummerRamificationStatements
import AnabelianGeometry.Foundations.Curves.KummerCoverFibres.Divisors
import AnabelianGeometry.Foundations.CurvesGoodReduction.KernelOfReduction.RiemannRochSpaces
import AnabelianGeometry.Foundations.CurvesGoodReduction.Curves.BasicProperties
import AnabelianGeometry.Foundations.Curves.FundamentalGroups.MaximalProPExtension.PlacesAbove

namespace PadicSections
namespace G

open PadicSections.B

section GenusLowerBound₂

variable {k F E : Type} [Field k] [Field F] [Algebra k F] [Field E] [Algebra F E] [Algebra k E]
  [IsScalarTower k F E]

theorem exists_place_liesOver₂ (V : HPlace k F) : ∃ W : HPlace k E, FunctionFieldPlaceLiesOver W V := by
  obtain ⟨W, hW⟩ := PadicSections.K.PlaceExtensionExistence.ext_exists (K := E) V.1
  refine ⟨⟨W, fun c => ?_, fun h => ?_⟩, ?_⟩
  · rw [IsScalarTower.algebraMap_apply k F E]; exact (hW _).2 (V.2.1 c)
  · apply V.2.2; rw [eq_top_iff]; intro a _
    exact (hW a).1 (h ▸ ValuationSubring.mem_top _)
  · ext a; simp [ValuationSubring.mem_comap, hW]

theorem placeLiesOver_of_placeLiesOver {W : HPlace k E} {V : HPlace k F} (hO : FunctionFieldPlaceLiesOver W V) : PlaceLiesOver₂ W V := by
  intro f; rw [← hO, ValuationSubring.mem_comap]

theorem valuation_algebraMap_eq_zpow_of_liesOver₂ {W : HPlace k E} {V : HPlace k F} (hO : FunctionFieldPlaceLiesOver W V) {t a : F} (ht : IsUnif V t)
    {z : ℤ} (ha : V.1.valuation a = V.1.valuation t ^ z) :
    W.1.valuation (algebraMap F E a) = W.1.valuation (algebraMap F E t) ^ z := by
  have hvt : V.1.valuation t ≠ 0 := Voc_unif_ne_zero V ht
  have ht0 : t ≠ 0 := by rintro rfl; exact hvt (by simp)
  have hu : V.1.valuation (a * (t ^ z)⁻¹) = 1 := by
    rw [map_mul, map_inv₀, map_zpow₀, ha, mul_inv_cancel₀ (zpow_ne_zero _ hvt)]
  have h1 := valuation_algebraMap_eq_one_of_liesOver (placeLiesOver_of_placeLiesOver hO) hu
  rw [map_mul, map_inv₀, map_zpow₀, map_mul, map_inv₀, map_zpow₀] at h1
  have hw : W.1.valuation (algebraMap F E t) ^ z ≠ 0 := by
    apply zpow_ne_zero
    rw [Ne, Valuation.zero_iff]
    exact (_root_.map_ne_zero _).2 ht0
  exact (mul_inv_eq_one₀ hw).1 h1

end GenusLowerBound₂


section GenusLowerBoundRamified

variable {k F E : Type} [Field k] [Field F] [Algebra k F] [Field E] [Algebra F E] [Algebra k E]
  [IsScalarTower k F E]

theorem eq_one_of_pow_eq_one_valueGroup₃ {Γ : Type} [LinearOrderedCommGroupWithZero Γ] {x : Γ} {n : ℕ}
    (hn : n ≠ 0) (h : x ^ n = 1) : x = 1 := by
  rcases lt_trichotomy x 1 with h1 | h1 | h1
  · exact absurd h (pow_lt_one₀ zero_le h1 hn).ne
  · exact h1
  · exact absurd h (one_lt_pow₀ h1 hn).ne'

end GenusLowerBoundRamified


end G
end PadicSections
