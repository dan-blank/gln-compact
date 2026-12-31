import ArtinConjecture.AllFieldsProofs.RigidSpaces.RegularityDescent.FlatBaseChange
import ArtinConjecture.AllFieldsProofs.FiniteFreeResolutions.Schanuel
import ArtinConjecture.AllFieldsProofs.FiniteFreeResolutions.SerreCriterion
set_option autoImplicit false

namespace ArtinAllFieldsProofs.RRegular3

open TensorProduct ArtinAllFieldsProofs.HomStack

theorem isRegularLocalRing_of_flat_of_finiteFreeResolution (A B : Type) [CommRing A] [CommRing B] [Algebra A B]
    [IsLocalHom (algebraMap A B)] [IsNoetherianRing A] [IsLocalRing A] [IsLocalRing B] [Module.Flat A B]
    (hG : ∀ (M : Type) [AddCommGroup M] [Module B M] [Module.Finite B M], ∃ n, HasFiniteFreeResolution₂ B M n) :
    IsRegularLocalRing A := by
  obtain ⟨n, hn⟩ := hG (B ⊗[A] IsLocalRing.ResidueField A)
  exact serre (finiteFreeResolution_of_tensor (fun g hg h => HasFiniteFreeResolution₂.ker_of_surjective h g hg) n _ hn)

end ArtinAllFieldsProofs.RRegular3
