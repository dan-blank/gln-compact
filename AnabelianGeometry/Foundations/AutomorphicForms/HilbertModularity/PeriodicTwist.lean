import Mathlib
import AnabelianGeometry.Foundations.AutomorphicForms.HilbertModularity.NarrowClassRepresentatives
import AnabelianGeometry.Foundations.AutomorphicForms.ProModularity.MatrixProducts
import AnabelianGeometry.Foundations.AutomorphicForms.ModularFunctions.PoissonSummation
import AnabelianGeometry.Foundations.NumberFields.UnramifiedCharacters.PrimesAndOrbits

noncomputable section

namespace PadicSections
namespace G
namespace RealQuadraticModularity

open Classical Finset NumberField

def Ce : Prop := ∀ (W : Subgroup (HE.GK ℚ)) [NumberField (Fx W)] (N : ℕ), TwoAdicTraceWeights.IsOpenContainingConjugations W → N ≠ 0 →
  ∃ 𝒜 : Finset (Ideal (𝓞 (Fx W))), IsNarrowClassRepresentatives W 𝒜 ∧
    ∀ 𝔱 ∈ 𝒜, IsCoprime 𝔱 (Ideal.span {(N : 𝓞 (Fx W))})

end RealQuadraticModularity
end G
end PadicSections
