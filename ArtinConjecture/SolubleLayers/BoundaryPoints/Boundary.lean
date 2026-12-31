import ArtinConjecture.SolubleLayers.PadicPeriods.PolydiscHolomorphic
import ArtinConjecture.SolubleLayers.BoundaryPoints.BoundaryRing.Generic
import ArtinConjecture.SolubleLayers.BoundaryPoints.BoundaryRing.Dense
import ArtinConjecture.SolubleLayers.BoundaryPoints.BoundaryRing.BoundaryFunction
import ArtinConjecture.SolubleLayers.BoundaryPoints.LayersAndTori
import ArtinConjecture.SolubleLayers.BoundaryPoints.Enlargement
noncomputable section
namespace ArtinSoluble.D
open Lines Matrix Filter
open PadicHodge (Qp)
variable {p : ℕ} [Fact p.Prime] {D : Fields p} {Y : Data D} {L L' : D.TotallyRealLayer} {J B B' W : Finset (Marked p)} {q : Marked p}
  {C : Type} [NormedField C] [NormedAlgebra (Qp p) C] {Z : Zeta Y C} {𝒯 𝒯' : Torus Y L} {η : L.G →* (Qp p)ˣ}

namespace Zeta
variable (Z 𝒯) (s : Seq Y)

def cst : Lim C := Lim.mk fun t => Z.const L (𝒯.twist (𝒯.ξ₀ * 𝒯.ξ Z.bd.toRoots t.2.1)) (Z.n t) / Z.scale L t

def Φ (f : 𝒯.Λ →+* Val p C) (B W : Finset (Marked p)) (b : Marked p → 𝒯.Λ) : Lim C :=
  ∑ q ∈ W, f (b q) * (Z.cst 𝒯 * (Z.flat 𝒯 s 1).raw 𝒯.S (insert q B)) ^ 2

end Zeta

end ArtinSoluble.D
