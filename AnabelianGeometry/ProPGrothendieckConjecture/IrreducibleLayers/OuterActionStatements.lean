import AnabelianGeometry.ProPGrothendieckConjecture.IrreducibleLayers.CommutingPowersStatements

noncomputable section
namespace ProPGrothendieck.IR
open AbsoluteGrothendieck
open ProPGrothendieck.SurfaceGroupOuterActions.C (IsZeroExtendedHom)
open ProPGrothendieck.MarkedSurfaceGroups (IsOpenCharacteristicSubgroup)
def TorsionUnitsOfGroupRing : Prop := ∀ (p : ℕ) [Fact p.Prime] (A : Type) [CommGroup A] [Finite A] (s : MonoidAlgebra ℤ_[p] A) (n : ℕ), p ≠ 2 → IsPGroup p A → s ^ p ^ n = 1 → ∃ a, s = .of _ _ a
end ProPGrothendieck.IR
