import AnabelianGeometry.ProPGrothendieckConjecture.FourPuncturedLine.MovingPointInvolution
import AnabelianGeometry.ProPGrothendieckConjecture.AbsoluteGenusZero.CoveringCorrespondences.DeterminantStatements
import AnabelianGeometry.ProPGrothendieckConjecture.CuspidalExtensions.SurfaceGroups.LiftingFiniteQuotients
import AnabelianGeometry.ProPGrothendieckConjecture.IrreducibleLayers.SurfaceGroupCase.Cohomology.CocyclesWithGivenValues
import AnabelianGeometry.ProPGrothendieckConjecture.MarkedGroups.AffineCurveTowers.Lemmas
import AnabelianGeometry.ProPGrothendieckConjecture.MarkedGroups.MarkedCurveFamilies.ImageOfPlace
import AnabelianGeometry.ProPGrothendieckConjecture.MarkedGroups.AffineCurveTowers.MarkedGroup
import AnabelianGeometry.ProPGrothendieckConjecture.ProSigmaFreeGroups.BranchPoints
import AnabelianGeometry.ProPGrothendieckConjecture.AbsoluteGenusZero.CoveringCorrespondences.GroupElementAction
import AnabelianGeometry.ProPGrothendieckConjecture.AbsoluteGenusZero.CoveringCorrespondences.ConjugationExtension
import AnabelianGeometry.ProPGrothendieckConjecture.AbsoluteGenusZero.ConstantExtension.CosetSums
import AnabelianGeometry.ProPGrothendieckConjecture.AbsoluteGenusZero.CuspCoordinates.CuspidalDivisorRoots
import AnabelianGeometry.ProPGrothendieckConjecture.ProSigmaHomConjecture.NonabelianOpenSubgroups
import AnabelianGeometry.ProPGrothendieckConjecture.SurfaceGroupActions.OpenImageFamilies.FiniteBranchPoints
import AnabelianGeometry.ProPGrothendieckConjecture.SurfaceGroupActions.OpenImageFamilies.ResidueFieldAction

noncomputable section
namespace ProPGrothendieck.FourPuncturedLine.K
open Multiplicative IntermediateField ProPGrothendieck.MeasureValuedCocycles ProPGrothendieck.MarkedLine ProPGrothendieck.SurfaceActionWeightCriterion
variable {p : ℕ} [Fact p.Prime] {k F Q : Type} [Field k] [CharZero k] [IsAlgClosed k] [Field F] [Algebra k F] [IsAlgClosed F]
omit [CharZero k] [IsAlgClosed k] [IsAlgClosed F] in
theorem exists_place_valuation_lt_one_of_transcendental₂ {w : F} (t : Transcendental k w) : ∃ V, IsPlaceTrivialOnConstants k V ∧ V.valuation w < 1 := by
  have : IsIntegrallyClosedIn (integralClosure k F).toSubring F := inferInstanceAs (IsIntegrallyClosedIn (integralClosure k F) F)
  obtain ⟨V, a, b⟩ := Subring.exists_le_valuationSubring_of_isIntegrallyClosedIn (R := (integralClosure k F).toSubring) (x := w⁻¹) fun o => t (IsAlgebraic.inv_iff.1 (IsIntegral.isAlgebraic o))
  exact ⟨V, ⟨fun o => b (o ▸ trivial), fun x hx => a hx.isIntegral⟩, valuation_lt_one_iff_zero_or_inv_not_mem.2 (.inr b)⟩
variable [Group Q] [TopologicalSpace Q] [Pf Q] (S : CuspidalExtension.ProPSurfaceGroup p 0 4 Q) {u : F} (x : k) (h : Ge k⟮u⟯ →* Q)
def cuspPlaces (u : F) : Set (ValuationSubring k⟮u⟯) := {W | ∃ i, ∃ z : k⟮u⟯, z.1 = cu u (algebraMap k F x) i ∧ W.valuation z < 1}
structure kgH : Prop where
  x0 : x ≠ 0
  x1 : x ≠ 1
  cv : Cv k⟮u⟯ ∅
  hc : Continuous h
  hs : Function.Surjective h
  hk : h.ker = MaxProPUnramifiedKernel _ (cuspPlaces x u) p
  cs : ∀ i W, IsPlaceTrivialOnConstants k W → W.valuation (cu u (algebraMap k F x) i) < 1 → ∃ q, h '' {s | ∀ z ∈ W, s.1 z ∈ W} = Set.range fun a => q * S.c i a * q⁻¹
variable {S x h} (H : kgH S x h)
include H
end ProPGrothendieck.FourPuncturedLine.K
