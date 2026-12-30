import AlgebraicGeometry.CurvesAndAbelianSchemes.Definitions.AutomorphicForm.CentreCutSiegelSet
import AlgebraicGeometry.CurvesAndAbelianSchemes.Definitions.AutomorphicForm.SiegelReduction

open Matrix NumberField UpperHalfPlane
open scoped MatrixGroups Modular

noncomputable section

namespace AutomorphicForm

namespace SiegelCovering

open AdelicSiegelSet SiegelCoordinates

section Adelic

open NumberField.AdelicLevel NumberField.AdelicVolume IsDedekindDomain Set SiegelReduction

variable (F : Type) [Field F] [NumberField F]

def CoversModCentre (D : Set (AdelicGL2 (𝓞 F) F)) : Prop :=
  ∀ g : AdelicGL2 (𝓞 F) F, ∃ γ : GL (Fin 2) F, ∃ z : (AdeleRing (𝓞 F) F)ˣ,
    globalPoints (𝓞 F) F γ * g * centralScalar (𝓞 F) F z ∈ D

variable {F}

theorem CoversModCentre.mono {D D' : Set (AdelicGL2 (𝓞 F) F)} (hDD' : D ⊆ D')
    (h : CoversModCentre F D) : CoversModCentre F D' := fun g => by
  obtain ⟨γ, z, hγ⟩ := h g
  exact ⟨γ, z, hDD' hγ⟩

end Adelic

end SiegelCovering

end AutomorphicForm
