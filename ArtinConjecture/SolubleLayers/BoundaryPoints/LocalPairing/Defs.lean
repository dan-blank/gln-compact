import ArtinConjecture.SolubleLayers.BoundaryPoints.Boundary
import ArtinConjecture.SolubleLayers.BoundaryPoints.Local.LocalGroups
import ArtinConjecture.SolubleLayers.SelmerGroups.Duality.TatePairingDefs
noncomputable section
namespace ArtinSoluble.D.Tests
open Lines Matrix Filter
open PadicHodge (Qp Γ)
open scoped TensorProduct
variable {p : ℕ} [Fact p.Prime] {D : Fields p} {Y : Data D} {L L' : D.TotallyRealLayer} {B W : Finset (Marked p)} {q : Marked p}
  {C : Type} [NormedField C] [NormedAlgebra (Qp p) C] {Z : Zeta Y C} {𝒯 𝒯' : Torus Y L} {τ : ZMod D.f}
  {ξ : P.Chars p (Fin 𝒯.k)} {μ : Γ p → (Qp p)ˣ}
variable {R : Type} [CommRing R]

def dual (β : Matrix (ZMod p) (ZMod p) R) (a : L.G → ZMod p → R) (g : L.G) : ZMod p → R := β *ᵥ a (L.isConj.θ g)

end ArtinSoluble.D.Tests
