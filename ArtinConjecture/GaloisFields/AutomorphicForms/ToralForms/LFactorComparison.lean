import Reciprocity.RegularWeight.GaloisRepresentations.LocalGlobal.WeilDeligneTwists
import Functoriality.SmallRank.Assembly.TensorProduct.CoreHypotheses
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
open Matrix LocalCorrespondence LocalCorrespondence.LF NumberField Polynomial
noncomputable section
namespace ArtinGaloisProofs.F8B_tor
variable {x : LocalCorrespondence.LF} {n : ℕ}

theorem whittaker_eq_of_iso {ρ ρ' : AutomorphicComparison.Rp (AutomorphicComparison.GLv (Fin n) x.v)} (h : AutomorphicRepresentationsGL.IsIsomorphicRep ρ ρ') (ψ : AddChar x.K Circle) :
    AutomorphicRepresentationsGL.Wh ρ ψ = AutomorphicRepresentationsGL.Wh ρ' ψ := by
  obtain ⟨e, he⟩ := h
  have he' : ∀ g z, ρ.π g (e.symm z) = e.symm (ρ'.π g z) := fun g z => e.injective (by simp [he])
  ext W
  constructor
  · rintro ⟨Λ, h1, y, rfl⟩
    exact ⟨Λ ∘ₗ e.symm.toLinearMap, fun u hu z => by simp [← he', h1 u hu], e y, funext fun g => by simp [← he]⟩
  · rintro ⟨Λ, h1, y, rfl⟩
    exact ⟨Λ ∘ₗ e.toLinearMap, fun u hu z => by simp [he, h1 u hu], e.symm y, funext fun g => by simp [he]⟩

end ArtinGaloisProofs.F8B_tor
end
