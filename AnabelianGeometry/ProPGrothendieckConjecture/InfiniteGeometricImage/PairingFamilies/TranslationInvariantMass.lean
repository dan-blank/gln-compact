import AnabelianGeometry.ProPGrothendieckConjecture.InfiniteGeometricImage.PairingFamilies.DensityBound
import AnabelianGeometry.ProPGrothendieckConjecture.VirtuallySolubleAction.BoundedFunctions.Pairs.InverseCharacter
import AnabelianGeometry.ProPGrothendieckConjecture.InfiniteGeometricImage.Centralizers.FormOfFamily
import AnabelianGeometry.ProPGrothendieckConjecture.CuspidalExtensions.Assembly.FiniteOrderExponent
import AnabelianGeometry.ProPGrothendieckConjecture.IrreducibleLayers.SurfaceGroupCase.Jets.PolynomialDegree
import Mathlib.GroupTheory.RegularWreathProduct

noncomputable section
namespace ProPGrothendieck.SO.U
open ProPGrothendieck.IR ProPGrothendieck.SO.C Multiplicative MulAction
open ProPGrothendieck.SurfaceGroupOuterActions.C (IsZeroExtendedHom)
open ProPGrothendieck.MarkedSurfaceGroups (IsOpenCharacteristicSubgroup)
open MulAut (conj)
open scoped Classical
variable {p : ℕ} [hp : Fact p.Prime] {Y : SurfaceActionWeightCriterion.ClosedProPSurfaceGroup p} {I : Subgroup Y.Q → Y.Q → Y.Q → ℤ_[p]} {U O : Subgroup Y.Q}
theorem exists_isProPSurfaceGroup_genus_add_two (Y : SurfaceActionWeightCriterion.ClosedProPSurfaceGroup p) : ∃ k, Nonempty (CuspidalExtension.ProPSurfaceGroup p (k + 2) 0 Y.Q) := by
  obtain ⟨k, e⟩ := Nat.exists_eq_add_of_le' Y.sf.1
  exact ⟨k, e ▸ ⟨⟨Y.a, Y.b, Fin.elim0, Y.pro, by simpa [CuspidalExtension.rel, rel] using Y.sf.2.1, fun D _ _ o x y z r => by simpa [funext_iff] using Y.sf.2.2 D o x y (by simpa [CuspidalExtension.rel, rel] using r)⟩⟩⟩
end ProPGrothendieck.SO.U
