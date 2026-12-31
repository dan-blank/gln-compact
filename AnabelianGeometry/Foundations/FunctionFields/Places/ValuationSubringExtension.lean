import Mathlib

namespace PadicSections
namespace H

theorem exists_valuationSubring_comap_eq₁₅ {F F' : Type} [Field F] [Field F'] (j : F →+* F') (O : ValuationSubring F) :
    ∃ B : ValuationSubring F', B.comap j = O := by
  obtain ⟨B, hle, hloc⟩ := (O.toLocalSubring.map j).exists_le_valuationSubring
  refine ⟨B, le_antisymm ?_ ?_⟩
  · intro x hx
    by_contra hxO
    have hx0 : x ≠ 0 := by rintro rfl; exact hxO O.zero_mem
    have hinv : x⁻¹ ∈ O := (O.mem_or_inv_mem x).resolve_left hxO
    let y : (O.toLocalSubring.map j).toSubring := ⟨j x⁻¹, Subring.mem_map.2 ⟨x⁻¹, hinv, rfl⟩⟩
    have hu : IsUnit (Subring.inclusion hle y) := by
      refine isUnit_iff_exists_inv.mpr ⟨⟨j x, hx⟩, Subtype.ext ?_⟩
      show j x⁻¹ * j x = 1
      rw [← map_mul, inv_mul_cancel₀ hx0, map_one]
    obtain ⟨z, hz⟩ := isUnit_iff_exists_inv.mp (hloc.map_nonunit y hu)
    obtain ⟨w, hw, hwz⟩ := Subring.mem_map.1 z.2
    have h1 : j x⁻¹ * j w = 1 := by
      have := congrArg Subtype.val hz
      rw [hwz]
      exact this
    rw [← map_mul, ← map_one j] at h1
    have h2 := j.injective h1
    have : w = x := by
      field_simp at h2
      exact h2
    exact hxO (this ▸ hw)
  · intro x hx
    exact hle (Subring.mem_map.2 ⟨x, hx, rfl⟩)

end H
end PadicSections
