import ArtinConjecture.SolubleLayers.BoundaryPoints.Hypotheses
import ArtinConjecture.SolubleLayers.BoundaryPoints.LayersAndTori
import ArtinConjecture.SolubleLayers.BoundaryPoints.Enlargement
noncomputable section
namespace ArtinSoluble.D
open Lines Matrix Filter
open PadicHodge (Qp)
variable {p : ℕ} [Fact p.Prime] {D : Fields p} {Y : Data D} {L L' : D.TotallyRealLayer} {J B B' W : Finset (Marked p)} {q : Marked p}
  {R A : Type} [CommRing R] [Algebra ℤ_[p] R] [CommRing A] [Algebra (Qp p) A] {K : LimitField p} {g : 𝔾 p}

namespace Task

def form (Δ : Finset (Marked p) → R) (J W : Finset (Marked p)) (b : Marked p → ℤ_[p]) : R :=
  ∑ I ∈ W.powerset, (∏ q ∈ W \ I, -b q) • Δ (J ∪ I)

end Task
open Task

end ArtinSoluble.D
