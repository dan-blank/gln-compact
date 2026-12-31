import ArtinConjecture.SolubleLayers.FittingIdeals.MainRepresentation.UniversalTwist
import ArtinConjecture.SolubleLayers.FittingIdeals.LargeModuli.Defs
import ArtinConjecture.SolubleLayers.FittingIdeals.SliceData.MeasureHypotheses
import ArtinConjecture.SolubleLayers.Algebra.CompleteLocalRings.Completeness
namespace ArtinSoluble.R
open IsLocalRing Iwasawa
variable {p : ℕ} [Fact p.Prime] {D : Setting p} {X : Slice D} {S : Set (Place p)} {k : Type} [Field k]

variable (X) in
theorem Moduli.axis_sub_one (x : D.W) : X.axis₀ (D.θ₀ x) - 1 ∈ maximalIdeal X.Λbar := by
  have := X.axis_finite.to_isIntegral.isLocalHom X.axis_injective
  rw [← map_one X.axis₀, ← map_sub]
  refine map_nonunit X.axis _ fun h => ?_
  simpa [D.constantCoeff_θ₀] using h.map MvPowerSeries.constantCoeff

variable (X) in
theorem Moduli.isRep_V (hS : pPlaces p ⊆ S) : X.V.IsRep X.Λbar S := by
  rw [Slice.V, D.V_map]; exact D.V_isRep _ (by simp) (axis_sub_one X) hS

end ArtinSoluble.R
