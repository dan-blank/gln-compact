import ArtinConjecture.SolubleLayers.LinearMethod.BoundaryRing
import ArtinConjecture.SolubleLayers.LinearMethod.BoundaryRing.Overconvergence
import ArtinConjecture.SolubleLayers.LinearMethod.BoundaryRing.Algebra
set_option autoImplicit false
noncomputable section
open scoped Polynomial
namespace ArtinAllFieldsProofs.AnalyticCoefficientValues
open ArtinSoluble ArtinSoluble.L Filter Topology

variable {p : ℕ} [Fact p.Prime] {G Λ : Type} [CommGroup G] [TopologicalSpace G] [IsFiniteZpModule p G] {E : Edge p G}
  [CommRing Λ] [IsLocalRing Λ] [IsNoetherianRing Λ] [IsAdicComplete (IsLocalRing.maximalIdeal Λ) Λ] [PComplete p Λ]

theorem isOver_inv {x : E.𝔸 Λ} (hx : x.IsOver) (hu : IsUnit x) : (↑hu.unit⁻¹ : E.𝔸 Λ).IsOver :=
  Bdry.IsOver.of_mul_eq_one hx hu.mul_val_inv

end ArtinAllFieldsProofs.AnalyticCoefficientValues
