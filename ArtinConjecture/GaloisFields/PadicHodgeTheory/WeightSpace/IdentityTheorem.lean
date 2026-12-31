import ArtinConjecture.GaloisFields.PadicHodgeTheory.DualNumberPoints.Tangent
import ArtinConjecture.GaloisFields.PadicHodgeTheory.DeRhamFamilies.TateCohomology
set_option autoImplicit false
open ArtinSoluble.P PadicHodge Filter Topology
namespace ArtinGalois.PadicLogIdentityTheorem
noncomputable section
variable {p : ℕ} [Fact p.Prime]
open ArtinGalois.DeRhamFamilies ArtinGalois.DualNumberPointsTangent

def InE {σ : Type} (E : IntermediateField ℚ_[p] (Qp p)) (χ : Chars p σ) : Prop := ∀ i, coord χ i ∈ E

end
end ArtinGalois.PadicLogIdentityTheorem
