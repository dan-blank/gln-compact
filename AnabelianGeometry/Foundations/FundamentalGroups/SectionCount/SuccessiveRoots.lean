import Mathlib
import AnabelianGeometry.Foundations.Statements.GenericTower.FrobeniusPush
import AnabelianGeometry.Foundations.Statements.GenericTower.Basic

noncomputable section

namespace PadicSections
namespace G

open B

theorem exists_valuationSubring_comap_eq₈ {L T : Type} [Field L] [Field T] (f : L →+* T) (V : ValuationSubring L) :
    ∃ O : ValuationSubring T, O.comap f = V := by
  obtain ⟨O, h, hloc⟩ := IsLocalRing.exists_factor_valuationRing (f.comp V.subtype)
  refine ⟨O, ?_⟩
  ext b
  rw [ValuationSubring.mem_comap]
  constructor
  · intro hb
    by_contra hbV
    have hb0 : b ≠ 0 := by rintro rfl; exact hbV V.zero_mem
    have hinv : b⁻¹ ∈ V := (V.mem_or_inv_mem b).resolve_left hbV
    have hnu : ¬ IsUnit (⟨b⁻¹, hinv⟩ : V) := by
      intro hu
      obtain ⟨c, hc⟩ := isUnit_iff_exists_inv.mp hu
      have : (b⁻¹ * c.1 : L) = 1 := congrArg Subtype.val hc
      have hcb : c.1 = b := by
        field_simp at this
        exact this
      exact hbV (hcb ▸ c.2)
    apply hnu
    apply hloc.map_nonunit
    refine isUnit_iff_exists_inv.mpr ⟨⟨f b, hb⟩, ?_⟩
    apply Subtype.ext
    simp [map_inv₀, hb0]
  · intro hb
    exact h ⟨b, hb⟩


end G

end PadicSections
