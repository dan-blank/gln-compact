import ArtinConjecture.GaloisFields.Statements.Slices.LocalSlicePieces
set_option autoImplicit false
open ArtinGalois.AutomorphicAnalyticInputs ArtinGalois.AdelicMeasuresSpectralDensities ArtinGalois.SliceCentralCharacter MeasureTheory
noncomputable section
namespace ArtinGaloisProofs.SlicePoincareMembership
variable {k : Type} [Field k] [NumberField k] {r : ℕ}
instance borel₂ : BorelSpace (RamanujanSelberg.G k r) := ⟨rfl⟩
end ArtinGaloisProofs.SlicePoincareMembership
