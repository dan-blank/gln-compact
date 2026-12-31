import ArtinConjecture.SolubleLayers.FittingIdeals.MainRepresentation.PresentedModule
import ArtinConjecture.SolubleLayers.FittingIdeals.Representability.FlatComplexes

namespace ArtinSoluble.R.Main

open TensorProduct LinearMap IsLocalRing RelFitting

variable {A G : Type} [CommRing A] [Group G] {F : Frame G} {𝔫 : Ideal A}

def Unipotent {W : Type} [AddCommGroup W] [Module A W] (ρ : Representation A G W) (H : Subgroup G) : Prop :=
  ∀ T S : Submodule A W, (∀ g, ∀ w ∈ T, ρ g w ∈ T) → (∀ g, ∀ w ∈ S, ρ g w ∈ S) →
    (∀ w ∈ T, (∀ g ∈ H, ρ g w - w ∈ S) → w ∈ S) → T ≤ S

end ArtinSoluble.R.Main
