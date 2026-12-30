import AlgebraicGeometry.CurvesAndAbelianSchemes.Definitions.AutomorphicForm.LocalOrbitalIntegral
import AlgebraicGeometry.CurvesAndAbelianSchemes.Definitions.AutomorphicForm.IsotypicCuspSpace

set_option autoImplicit false

open NumberField IsDedekindDomain

namespace AutomorphicForm

section UnitFactorizableRefined

variable (K : Type) [Field K] [NumberField K]

def IsUnitFactorizableOfTypeAt (tys : ArchTypeFamily K)
    (U : Subgroup (GL (Fin 2) (AdeleRing (𝓞 K) K))) (S : Finset (HeightOneSpectrum (𝓞 K)))
    (f : GL (Fin 2) (AdeleRing (𝓞 K) K) → ℂ) : Prop :=
  IsUnitFactorizableAt K U S f ∧ IsArchBiFinite K tys f

variable {K}

theorem IsUnitFactorizableOfTypeAt.mono {tys : ArchTypeFamily K}
    {U V : Subgroup (GL (Fin 2) (AdeleRing (𝓞 K) K))} (hUV : U ≤ V)
    {S : Finset (HeightOneSpectrum (𝓞 K))} {f : GL (Fin 2) (AdeleRing (𝓞 K) K) → ℂ}
    (hf : IsUnitFactorizableOfTypeAt K tys V S f) : IsUnitFactorizableOfTypeAt K tys U S f :=
  ⟨hf.1.mono K hUV, hf.2⟩

variable (K)

end UnitFactorizableRefined

end AutomorphicForm
