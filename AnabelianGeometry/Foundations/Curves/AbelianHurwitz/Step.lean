import Mathlib
import AnabelianGeometry.Foundations.Curves.KummerHurwitz.Main
import AnabelianGeometry.Foundations.Curves.SClassGroup.PrincipalDivisorDegree
import AnabelianGeometry.Foundations.Curves.GoodReductionRankOne.LayerSubgroups
import AnabelianGeometry.Foundations.CurvesGoodReduction.GaussRing.FiniteExtensionFunctionField
import AnabelianGeometry.Foundations.CurvesGoodReduction.Curves.BasicProperties
import AnabelianGeometry.Foundations.Statements.DigitWordLemma.WordCharacter
import AnabelianGeometry.Foundations.LocalFields.WittRing.Statement

noncomputable section

namespace PadicSections
namespace G

open B

theorem exists_valuationSubring_comap_eq₁₀ {F M : Type} [Field F] [Field M] (f : F →+* M) (v : ValuationSubring F) :
    ∃ W : ValuationSubring M, W.comap f = v := by
  obtain ⟨W, hW1, hW2⟩ := (LocalSubring.map f v.toLocalSubring).exists_le_valuationSubring
  refine ⟨W, le_antisymm ?_ ?_⟩
  · intro x hx
    by_contra hxv
    have hxi : x⁻¹ ∈ v := (v.mem_or_inv_mem x).resolve_left hxv
    have hx0 : x ≠ 0 := by rintro rfl; exact hxv v.zero_mem
    have hmem : f x⁻¹ ∈ (LocalSubring.map f v.toLocalSubring).toSubring := ⟨x⁻¹, hxi, rfl⟩
    have hu : IsUnit (Subring.inclusion hW1 ⟨f x⁻¹, hmem⟩) := by
      refine IsUnit.of_mul_eq_one (⟨f x, hx⟩ : W.toSubring) ?_
      apply Subtype.ext
      show f x⁻¹ * f x = 1
      rw [← map_mul, inv_mul_cancel₀ hx0, map_one]
    have hu' := hW2.map_nonunit _ hu
    obtain ⟨b, hb⟩ := isUnit_iff_exists_inv.1 hu'
    obtain ⟨y, hy, hyb⟩ := b.2
    have h1 : f (x⁻¹ * y) = 1 := by
      rw [map_mul, hyb]
      exact congrArg Subtype.val hb
    have h2 : x⁻¹ * y = 1 := f.injective (h1.trans (map_one f).symm)
    have hyx : x = y := (inv_mul_eq_one₀ hx0).1 h2
    exact hxv (hyx ▸ hy)
  · intro x hx
    exact hW1 ⟨x, hx, rfl⟩

end G
end PadicSections
