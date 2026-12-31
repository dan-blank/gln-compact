import Mathlib
import AnabelianGeometry.Foundations.CurvesGoodReduction.Curves.BasicProperties
import AnabelianGeometry.Foundations.FieldTheory.UniversalDomain.Main
import AnabelianGeometry.Foundations.AbelianVarieties.TorsionZeroCount.Algebraicity

noncomputable section

open Classical IntermediateField

namespace PadicSections.G.Mv

open PadicSections.G.ThetaVarieties

namespace TorsionToValuationRings

theorem ne_top {F : Type} [Field F] (V : ValuationSubring F) {r : F} (hr : r ≠ 0)
    (hv : V.valuation r < 1) : V ≠ ⊤ := by
  intro e
  have h1 : r⁻¹ ∈ V := by rw [e]; trivial
  have h2 := (V.valuation_le_one_iff r⁻¹).2 h1
  rw [map_inv₀] at h2
  have h3 : V.valuation r ≠ 0 := by rw [Ne, Valuation.zero_iff]; exact hr
  have := (inv_le_one₀ (zero_lt_iff.2 h3)).1 h2
  exact absurd hv (not_lt.2 this)

end TorsionToValuationRings

end PadicSections.G.Mv
