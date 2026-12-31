import AnabelianGeometry.ProPGrothendieckConjecture.InfiniteGeometricImage.CommutatorCocycles.VertexForm
import AnabelianGeometry.ProPGrothendieckConjecture.InfiniteGeometricImage.FreeProPQuotients.FreeBasis
import AnabelianGeometry.ProPGrothendieckConjecture.VirtuallySolubleAction.TriangularCocycles.Lemmas.Part01
import AnabelianGeometry.ProPGrothendieckConjecture.VirtuallySolubleAction.TriangularCocycles.PrescribedProduct

noncomputable section
namespace ProPGrothendieck.SO.X
open ProPGrothendieck.VirtuallySolubleAction ProPGrothendieck.IR Matrix ProPGrothendieck.SO.U Finset
open ProPGrothendieck.SurfaceActionWeightCriterion (ClosedProPSurfaceGroup)
open scoped Classical
variable {p : ℕ} [Fact p.Prime] {Y : ClosedProPSurfaceGroup p} {G : Subgroup (MulAut Y.Q)} {U₀ U : Subgroup Y.Q} {I : Type} [Fintype I]
def FormArraySum {V : Type} (τ : Finset (Subgroup Y.Q × V)) (y : I → Subgroup Y.Q × V → ℂ_[p]) (s : I → Subgroup Y.Q → ℂ_[p]) (b : V → Finset I → ℂ_[p]) : ℂ_[p] := ∑ i, ∑ t ∈ τ, y i t * ph (s · t.1) (univ.erase i) (b t.2)
end ProPGrothendieck.SO.X
