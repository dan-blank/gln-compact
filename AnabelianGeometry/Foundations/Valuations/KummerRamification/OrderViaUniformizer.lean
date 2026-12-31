import Mathlib
import AnabelianGeometry.Foundations.Curves.PointsReconstruction.ConstantFieldLevel
import AnabelianGeometry.Foundations.FundamentalGroups.Reconstruction.OrdinarityOverConstants
import AnabelianGeometry.Foundations.Curves.KummerPlaces.PlacesOverAndUnder
import AnabelianGeometry.Foundations.Curves.KummerPlaces.Main

noncomputable section
namespace PadicSections
namespace G

section Ord
variable {F : Type} [Field F]

theorem aRes5H1_exists_lt {V : ValuationSubring F} (hV : V ≠ ⊤) :
    ∃ a : F, a ≠ 0 ∧ V.valuation a < 1 := by
  by_contra hc
  push Not at hc
  apply hV
  rw [eq_top_iff]
  intro b _
  by_contra hb
  have hb0 : b ≠ 0 := by rintro rfl; exact hb V.zero_mem
  have h1 := hc b⁻¹ (inv_ne_zero hb0)
  rw [map_inv₀] at h1
  have h2 : 1 < V.valuation b := by
    rw [← not_le, ValuationSubring.valuation_le_one_iff]; exact hb
  have h0 : 0 < V.valuation b := lt_trans zero_lt_one h2
  have := (one_le_inv₀ h0).1 h1
  exact absurd h2 (not_lt.2 this)

theorem aRes5H1_unif_ne {V : ValuationSubring F} (hV : V ≠ ⊤) {t : F}
    (ht : ∀ a : F, V.valuation a < 1 → V.valuation a ≤ V.valuation t) : V.valuation t ≠ 0 := by
  intro h0
  obtain ⟨a, ha0, ha⟩ := aRes5H1_exists_lt hV
  have := ht a ha
  rw [h0, le_zero_iff, Valuation.zero_iff] at this
  exact ha0 this

theorem aRes5H1_unif_eq {V : ValuationSubring F} {t t' : F} (ht : V.valuation t < 1)
    (htm : ∀ a : F, V.valuation a < 1 → V.valuation a ≤ V.valuation t) (ht' : V.valuation t' < 1)
    (htm' : ∀ a : F, V.valuation a < 1 → V.valuation a ≤ V.valuation t') :
    V.valuation t = V.valuation t' :=
  le_antisymm (htm' t ht) (htm t' ht')

theorem aRes5H1_ord_of {V : ValuationSubring F} {f t : F} {m : ℤ} (ht : V.valuation t < 1)
    (htm : ∀ a : F, V.valuation a < 1 → V.valuation a ≤ V.valuation t)
    (h : HasOrderAtValuationSubring V f m) : V.valuation f = V.valuation t ^ m := by
  obtain ⟨t', ht', htm', hv⟩ := h
  rw [hv, aRes5H1_unif_eq ht' htm' ht htm]

end Ord

end G
end PadicSections
end
