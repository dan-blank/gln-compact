import ArtinConjecture.GaloisFields.PadicHodgeTheory.DeRhamFamilies.Hypotheses
import ArtinConjecture.GaloisFields.PadicHodgeTheory.TwoSidedSeries.Defs
set_option autoImplicit false
open ArtinSoluble.P PadicHodge Filter
open scoped TensorProduct
namespace ArtinGalois.DualNumberPointsTangent
noncomputable section
variable {p : ℕ} [Fact p.Prime]
open ArtinGalois.DeRhamFamilies

def lamHom {σ : Type} [Fintype σ] (π : Γ p → σ → ℤ_[p]) (lam : σ → Qp p) (g : Γ p) : Qp p :=
  ∑ i, lam i * ((π g i : ℚ_[p]) : Qp p)

end
end ArtinGalois.DualNumberPointsTangent
