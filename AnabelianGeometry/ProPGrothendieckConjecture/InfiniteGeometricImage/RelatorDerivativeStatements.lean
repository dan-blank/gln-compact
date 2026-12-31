import AnabelianGeometry.ProPGrothendieckConjecture.InfiniteGeometricImage.OrthogonalPairStatements
import AnabelianGeometry.ProPGrothendieckConjecture.VirtuallySolubleAction.Statements.Slices

noncomputable section
namespace ProPGrothendieck.SO.X
open ProPGrothendieck.VirtuallySolubleAction ProPGrothendieck.IR Matrix ProPGrothendieck.SO.U
open ProPGrothendieck.SurfaceActionWeightCriterion (ClosedProPSurfaceGroup)
open ProPGrothendieck.MarkedSurfaceGroups (IsOpenCharacteristicSubgroup)
open scoped Classical
section
variable (p : ℕ) [Fact p.Prime] {V : Type} [Group V] [TopologicalSpace V] {h : ℕ} (x : Fin h ⊕ Fin h → V) (δ : Fin h ⊕ Fin h → V →₀ ℤ)
def IsRelatorDerivative : Prop := (∀ (S : Type) [Fintype S] (ρ : V → Matrix S S ℂ_[p]) w, VirtuallySolubleAction.IsContinuousMatrixAction ρ → ((∃ b ∈ MatrixCocycles₃ ρ, b ∘ x = w) ↔ ∑ j, ((δ j).sum fun u n => n • ρ u) *ᵥ w j = 0)) ∧
  ∀ (R : Type) [CommRing R] (θ : V →* R) w, ∑ j, ((δ j).sum fun u n => n • θ u) * w j = SurfaceGroupOuterActions.mu (θ ∘ x - 1) w
variable {p}
end
structure RelatorLayer {p : ℕ} [Fact p.Prime] {Y : ClosedProPSurfaceGroup p} (U : Subgroup Y.Q) where
  h : ℕ
  x : Fin h ⊕ Fin h → U
  χ : U →* SurfacePowerSeriesRing p h
  δ : Fin h ⊕ Fin h → U →₀ ℤ
  uv : IsUniversalSurfaceCharacter x χ
  fd : IsRelatorDerivative p x δ
end ProPGrothendieck.SO.X
