import Mathlib
import AnabelianGeometry.Foundations.Statements.CurveModels.Constants
import AnabelianGeometry.Foundations.Curves.FrobeniusFixedPlaces.Layer
import AnabelianGeometry.Foundations.Curves.IntegralModelBasis.ScalingToUnit
noncomputable section
open Classical Polynomial
namespace PadicSections.G.LocalCurveModels
open PadicSections.B

section
variable {l : ℕ} [Fact l.Prime] {Ω κ : Type} [Field Ω] [Field κ] (b : ConstantFieldWithResidueMap l Ω κ)

theorem mem_maximalIdeal_iff_residue_eq_zero {x : b.O} : x ∈ IsLocalRing.maximalIdeal b.O ↔ b.r x = 0 := by
  have hl : IsLocalHom b.r := b.ok.1.2.2
  rw [IsLocalRing.mem_maximalIdeal, mem_nonunits_iff]
  constructor
  · intro h; by_contra h'; exact h ((isUnit_map_iff b.r x).1 (Ne.isUnit h'))
  · intro h hu; have := hu.map b.r; rw [h] at this; exact not_isUnit_zero this

end
end PadicSections.G.LocalCurveModels
