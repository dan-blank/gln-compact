import ArtinConjecture.SolubleLayers.BoundaryPoints.Torus
import ArtinConjecture.SolubleLayers.BoundaryPoints.Tame
noncomputable section
namespace ArtinSoluble.D
open Lines Matrix Filter
open PadicHodge (Qp)
variable {p : ℕ} [Fact p.Prime] {D : Fields p} {Y : Data D} {L L' : D.TotallyRealLayer} {J B B' W : Finset (Marked p)} {q : Marked p}

namespace Torus
variable {𝒯 𝒯' 𝒯'' : Torus Y L}

theorem Full.mono (h : 𝒯.Full) (k : 𝒯.S ⊆ 𝒯'.S) : 𝒯'.Full := fun J hJ => (h J hJ).imp fun _ a => a.mono subset_rfl k

variable (𝒯)

end Torus
end ArtinSoluble.D
