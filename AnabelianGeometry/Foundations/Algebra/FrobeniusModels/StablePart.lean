import Mathlib

noncomputable section

namespace PadicSections
namespace G
namespace StableImageTrace

def stab {R M : Type} [CommRing R] [AddCommGroup M] [Module R M] (T : M →ₗ[R] M) :
    Submodule R M :=
  ⨅ m : ℕ, LinearMap.range (T ^ m)

def Fit : Prop :=
  ∀ (R : Type) [CommRing R] [IsLocalRing R] [IsArtinianRing R]
    (M : Type) [AddCommGroup M] [Module R M] [Module.Free R M] [Module.Finite R M]
    (T : M →ₗ[R] M),
    (∃ C : Submodule R M, IsCompl (stab T) C) ∧ Module.Free R (stab T)

end StableImageTrace
end G
end PadicSections
