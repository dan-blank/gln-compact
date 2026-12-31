import ArtinConjecture.GaloisFields.Statements.LocalKernels.SpectralKernel
set_option autoImplicit false
open NumberField
noncomputable section
namespace ArtinGalois.AutomorphicHeckeAnalysis.SpecialVectorForMirabolic
open ArtinGalois.EllipticWhittakerLocal ArtinGalois.AutomorphicHeckeAnalysis.CompactMirabolicSubgroup

def SpecialVectorExistsMirabolic : Prop := ∀ (x : LocalCorrespondence.LF) (D : LocalCorrespondence.Ms x) (r' : ℕ) (V₀ : Set (Matrix (Fin (r' + 1)) (Fin (r' + 1)) x.K))
  (P0 : Subgroup (x.G (r' + 1))) (ψ0 : x.G (r' + 1) → ℂ), IsCompactMirabolicDatum D.ψ V₀ P0 ψ0 →
  ∀ σ : LocalCorrespondence.Irr x (r' + 1), σ.Generic → ∃ W ∈ σ.Wh D.ψ⁻¹, SpecialD D V₀ W

end ArtinGalois.AutomorphicHeckeAnalysis.SpecialVectorForMirabolic
