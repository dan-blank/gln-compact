import AnabelianGeometry.ProPGrothendieckConjecture.InfiniteGeometricImage.Centralizers.Averages
import ForMathlib.Compatibility.MemLp

noncomputable section
namespace ProPGrothendieck.SO.C
open Filter Polynomial ProPGrothendieck.IR
open ProPGrothendieck.SurfaceActionWeightCriterion (ClosedProPSurfaceGroup)
open ProPGrothendieck.SurfaceGroupOuterActions.C (IsZeroExtendedHom)
open ProPGrothendieck.MarkedSurfaceGroups (IsOpenCharacteristicSubgroup)
open MulAut (conj)
variable {p : ℕ} [hp : Fact p.Prime] {Y : ClosedProPSurfaceGroup p} {U O W : Subgroup Y.Q} {k s t u σ : MulAut Y.Q} {f : Y.Q → ℤ_[p]} {S : ℤ_[p][X]}
variable (s t) in
def IsStrictInvariantTower : Prop := ∀ V : Subgroup Y.Q, IsOpen (V : Set Y.Q) → IsOpen (nx p s t V : Set Y.Q) ∧ nx p s t V < V ∧ ∀ k ∈ Subgroup.closure {s, t} ⊔ In Y, IsOpenInvariant k V → IsOpenInvariant k (nx p s t V)
variable (T : IsStrictInvariantTower s t) {V : Subgroup Y.Q}
include T
end ProPGrothendieck.SO.C
