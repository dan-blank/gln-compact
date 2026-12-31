import ArtinConjecture.AllFields.GammaSpaces.CyclicTower.DirectSystemDefs
import ArtinConjecture.AllFields.BaseChange.LefschetzCongruence.Lefschetz.LayerDefs
noncomputable section
namespace ArtinAllFields.GammaSpaceModel
open CategoryTheory ArtinSoluble Iwasawa IsLocalRing

variable {p n r : ℕ} [Fact p.Prime] {S κ W R Γ Λ : Type} [Field κ] [CommRing W] [CommRing R] [CommGroup Γ] [TopologicalSpace Γ] [CommGroup Λ]

namespace Lim

abbrev ev (ν : Λ →* Γ) : MonoidAlgebra W Λ →ₐ[W] Iwasawa W Γ := MonoidAlgebra.lift _ _ _ ((of W).comp ν)

end Lim
end ArtinAllFields.GammaSpaceModel
