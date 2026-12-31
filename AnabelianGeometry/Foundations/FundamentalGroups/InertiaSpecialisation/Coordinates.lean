import Mathlib
import AnabelianGeometry.Foundations.Valuations.GaussRing.OfSpecialisationDatum
import AnabelianGeometry.Foundations.Valuations.AttainedBound.DependentFormBasic
import AnabelianGeometry.Foundations.FundamentalGroups.KummerCharacters.InertiaGeneratorLemmas

noncomputable section

namespace PadicSections
namespace G
namespace CompatibleLocalCoordinates

open B GenusZeroSpecialisation HR SpecialisationDatum

theorem inv_mem {K : Type} [Field K] {l n : ℕ} {a : Fin n → Option (HE.Cl K)}
    {u : ValuationSubring (HE.Cl K)} (D : Dat l a u) (x : MarkedLineTower l a) (hx : x ∈ D.w)
    (hj : D.j (IsLocalRing.residue D.w ⟨x, hx⟩) ≠ 0) :
    ∃ h : x⁻¹ ∈ D.w, D.j (IsLocalRing.residue D.w ⟨x⁻¹, h⟩) =
      (D.j (IsLocalRing.residue D.w ⟨x, hx⟩))⁻¹ := by
  have hr : IsLocalRing.residue D.w ⟨x, hx⟩ ≠ 0 := fun h => hj (by rw [h, map_zero])
  rw [IsLocalRing.residue_ne_zero_iff_isUnit] at hr
  obtain ⟨v, hv⟩ := hr
  have hx0 : x ≠ 0 := by
    rintro rfl
    apply hj
    have : (⟨0, hx⟩ : D.w) = 0 := rfl
    rw [this, map_zero, map_zero]
  have h1 : ((v⁻¹ : D.wˣ) : D.w).1 = x⁻¹ := by
    have e : (v : D.w).1 * ((v⁻¹ : D.wˣ) : D.w).1 = 1 := by
      have := congrArg Subtype.val v.mul_inv
      exact this
    rw [hv] at e
    exact (eq_inv_of_mul_eq_one_right e)
  have hmem : x⁻¹ ∈ D.w := h1 ▸ ((v⁻¹ : D.wˣ) : D.w).2
  refine ⟨hmem, ?_⟩
  apply eq_inv_of_mul_eq_one_left
  rw [← map_mul, ← map_mul]
  have : (⟨x⁻¹, hmem⟩ : D.w) * ⟨x, hx⟩ = 1 := Subtype.ext (inv_mul_cancel₀ hx0)
  rw [this, map_one, map_one]

end CompatibleLocalCoordinates
open B GenusZeroSpecialisation HR SpecialisationDatum

end G
end PadicSections
