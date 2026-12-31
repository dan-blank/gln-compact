import AnabelianGeometry.ProPGrothendieckConjecture.InfiniteGeometricImage.PlaneStatements
import AnabelianGeometry.ProPGrothendieckConjecture.MarkedGroups.MarkedCurveFamilies.Part01
import AnabelianGeometry.ProPGrothendieckConjecture.MarkedGroups.MarkedCurveFamilies.Part04
import AnabelianGeometry.ProPGrothendieckConjecture.SurfaceGroupActions.OpenImage.Normaliser
import AnabelianGeometry.ProPGrothendieckConjecture.SurfaceGroupActions.HigherDimensionalBase.Main
import AnabelianGeometry.ProPGrothendieckConjecture.SurfaceGroupActions.OneFibre.Conclusion
import AnabelianGeometry.ProPGrothendieckConjecture.SurfaceGroupActions.OpenImage.FiniteSetOrbit
import AnabelianGeometry.ProPGrothendieckConjecture.SurfaceGroupActions.OpenImage.ContinuousAutomorphisms
import AnabelianGeometry.ProPGrothendieckConjecture.SurfaceGroupActions.OpenImage.DifferenceQuotients
import AnabelianGeometry.ProPGrothendieckConjecture.SurfaceGroupActions.OpenImage.MovedCharacter
import AnabelianGeometry.ProPGrothendieckConjecture.SurfaceGroupActions.OpenImage.ActionNearIdentity
import AnabelianGeometry.ProPGrothendieckConjecture.SurfaceGroupActions.OpenImage.PowersTendToIdentity
import AnabelianGeometry.ProPGrothendieckConjecture.SurfaceGroupActions.OpenImage.OpenNormalSubgroup
import AnabelianGeometry.ProPGrothendieckConjecture.SurfaceGroupActions.OneFibre.Main
import AnabelianGeometry.ProPGrothendieckConjecture.VirtuallySolubleAction.Logarithms.LeafAction.Cocycles
import AnabelianGeometry.ProPGrothendieckConjecture.VirtuallySolubleAction.Logarithms.IndexOfCharacter.ExtensionByZero
import AnabelianGeometry.ProPGrothendieckConjecture.VirtuallySolubleAction.UniversalCharacter.DeckGroupFaithful
import AnabelianGeometry.ProPGrothendieckConjecture.VirtuallySolubleAction.Logarithms.MatrixLogarithm.LieAlgebra
import AnabelianGeometry.ProPGrothendieckConjecture.IrreducibleLayers.SurfaceGroupCase.Layers.Frame
import AnabelianGeometry.ProPGrothendieckConjecture.IrreducibleLayers.SurfaceGroupCase.Lemmas.Part03
import AnabelianGeometry.ProPGrothendieckConjecture.MarkedGroups.InertiaAndFiniteOrbits.InertiaCharacter

noncomputable section
namespace ProPGrothendieck.SO.H
open Filter Topology ProPGrothendieck.VirtuallySolubleAction ProPGrothendieck.IR ProPGrothendieck.SurfaceActionWeightCriterion
open ProPGrothendieck.SurfaceGroupOuterActions.C (IsZeroExtendedHom)
open ProPGrothendieck.MarkedSurfaceGroups (IsOpenCharacteristicSubgroup)
open scoped Pointwise
theorem exists_actsOnSecondHomologyBy {p : ℕ} [Fact p.Prime] {Y : ClosedProPSurfaceGroup p} {k : MulAut Y.Q} (c : Continuous k) : ∃ u : ℤ_[p]ˣ, AbsoluteGrothendieck.NodalSurfaceGroup.ActsOnSecondHomologyBy p (tp Y.a) (tp Y.b) k u := by
  choose z hz using fun e => AbsoluteGrothendieck.CharacterOnH2FromWeights.SecondHomologyWeight.wt_by p (isProPSurfaceGroup_surfaceSystem_top Y.sf) e
  obtain ⟨l, m, a, b, o⟩ := FinitelyGeneratedFields.et_ex_one Y.sf
  have := (h2_action_iff_forall_om_comp_eq_mul _ _ _ _).1 (hz k⁻¹) (l.comp k.toMonoidHom) (m.comp k.toMonoidHom) (a.comp c) (b.comp c)
  replace this : 1 = z k⁻¹ * om p (k ∘ Y.a) (k ∘ Y.b) l m := by simpa [om, ← o] using this
  rw [(h2_action_iff_forall_om_comp_eq_mul _ _ _ _).1 (hz k) l m a b, o, mul_one, mul_comm] at this
  exact ⟨.mkOfMulEqOne _ _ this.symm, hz k⟩
end ProPGrothendieck.SO.H
