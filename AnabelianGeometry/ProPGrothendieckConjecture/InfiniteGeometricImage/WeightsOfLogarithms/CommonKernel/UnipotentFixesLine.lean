import AnabelianGeometry.ProPGrothendieckConjecture.InfiniteGeometricImage.LogarithmStatements
import AnabelianGeometry.ProPGrothendieckConjecture.VirtuallySolubleAction.Logarithms.MatrixLogarithm.LieAlgebra
import AnabelianGeometry.ProPGrothendieckConjecture.SurfaceGroupActions.WeightCriterion.ConstantsProjection
import AnabelianGeometry.ProPGrothendieckConjecture.InfiniteGeometricImage.Centralizers.DualBasis
import AnabelianGeometry.ProPGrothendieckConjecture.InfiniteGeometricImage.FreeQuotientStatements
import AnabelianGeometry.ProPGrothendieckConjecture.InfiniteGeometricImage.WeightsOfLogarithms.Planes.LongWords
import AnabelianGeometry.ProPGrothendieckConjecture.VirtuallySolubleAction.FiniteOrbits.FrattiniQuotient
import AnabelianGeometry.ProPGrothendieckConjecture.IrreducibleLayers.OuterActionStatements

noncomputable section
namespace ProPGrothendieck.SO.F
open Filter Topology Matrix Module ProPGrothendieck.VirtuallySolubleAction ProPGrothendieck.MarkedExtensions₂.B ProPGrothendieck.SO.C
open ProPGrothendieck.SurfaceActionWeightCriterion (ClosedProPSurfaceGroup Ac)
open ProPGrothendieck.SurfaceGroupOuterActions (bc)
open ProPGrothendieck.SurfaceGroupOuterActions.C (IsZeroExtendedHom)
open ProPGrothendieck.MarkedSurfaceGroups (IsOpenCharacteristicSubgroup)
open ProPGrothendieck.HyperbolicCurves (lg)
variable {p : ℕ} [Fact p.Prime] {Y : ClosedProPSurfaceGroup p} {Z : Ac Y} {O : Subgroup Y.Q} {n : ℕ} {ρ : Z.E →* Matrix (Fin n) (Fin n) ℚ_[p]} {φ : Fin n → Y.Q → ℚ_[p]}
variable (O ρ φ) in
def layerInCoordinates : Prop := IsVirtuallyOuterModule ρ ∧ LinearIndependent ℚ_[p] φ ∧ (∀ l : Y.Q → ℂ_[p], IsZeroExtendedHom O l ↔ ∃ x, lgF φ x = l) ∧ ∀ e (x : _ → ℂ_[p]),
  lgF φ (bc (ρ e⁻¹) *ᵥ x) = lgF φ x ∘ Z.κ e ∧ (HyperbolicCurves.ActsTriviallyOnFrattiniQuotient p ⊤ (Z.κ e⁻¹) → lgF φ (lm p (bc (ρ e⁻¹)) *ᵥ x) = lg (Z.κ e) (lgF φ x))
variable (K : layerInCoordinates O ρ φ)
include K
variable {J : Subgroup Z.E} (hJ : ∀ e ∈ J, HyperbolicCurves.ActsTriviallyOnFrattiniQuotient p ⊤ (Z.κ e)) {e : Z.E} (m : e ∈ J)
include hJ m
omit K hJ m
end ProPGrothendieck.SO.F
