import Mathlib

namespace PadicSections
namespace G
namespace ValuationExtensionAlgebraic

theorem ext_val {T T' : Type} [Field T] [Field T'] (e : T' →+* T) (P : ValuationSubring T') :
    ∃ V : ValuationSubring T, ∀ z, e z ∈ V ↔ z ∈ P := by
  obtain ⟨V, h, hloc⟩ := (LocalSubring.map e P.toLocalSubring).exists_le_valuationSubring
  refine ⟨V, fun z => ⟨fun hz => ?_, fun hz => ?_⟩⟩
  · by_contra hzP
    have hz0 : z ≠ 0 := by rintro rfl; exact hzP P.zero_mem
    have hinv : z⁻¹ ∈ P := (P.mem_or_inv_mem z).resolve_left hzP
    have hmem : e z⁻¹ ∈ (LocalSubring.map e P.toLocalSubring).toSubring := by
      rw [LocalSubring.map_toSubring]; exact ⟨z⁻¹, hinv, rfl⟩
    let a : (LocalSubring.map e P.toLocalSubring).toSubring := ⟨e z⁻¹, hmem⟩
    have hu : IsUnit (Subring.inclusion h a) := by
      refine isUnit_iff_exists_inv.mpr ⟨(⟨e z, hz⟩ : V.toSubring), ?_⟩
      apply Subtype.ext
      show e z⁻¹ * e z = 1
      rw [← map_mul, inv_mul_cancel₀ hz0, map_one]
    obtain ⟨b, hb⟩ := isUnit_iff_exists_inv.mp (hloc.map_nonunit a hu)
    have hbv : (b : T) = e z := by
      have h1 : (e z⁻¹) * (b : T) = 1 := congrArg Subtype.val hb
      rw [eq_inv_of_mul_eq_one_right h1, map_inv₀, inv_inv]
    have hbm : (b : T) ∈ P.toSubring.map e := b.2
    obtain ⟨w, hw, hwe⟩ := Subring.mem_map.mp hbm
    rw [hbv] at hwe
    exact hzP (e.injective hwe ▸ hw)
  · exact h (show e z ∈ (LocalSubring.map e P.toLocalSubring).toSubring by
      rw [LocalSubring.map_toSubring]; exact ⟨z, hz, rfl⟩)

end ValuationExtensionAlgebraic
end G
end PadicSections
