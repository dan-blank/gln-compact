import AnabelianGeometry.ProPGrothendieckConjecture.FourPuncturedLine.MovingPointInvolution
import AnabelianGeometry.ProPGrothendieckConjecture.HyperbolicCurves.Reductions.Part01
import AnabelianGeometry.ProPGrothendieckConjecture.HyperbolicCurves.WeightZeroKernel.FieldAction
import AnabelianGeometry.ProPGrothendieckConjecture.AbsoluteGenusZero.DivisibleElements.Main
import AnabelianGeometry.ProPGrothendieckConjecture.MarkedGroups.CyclotomicCharacter.InfiniteImage
import AnabelianGeometry.ProPGrothendieckConjecture.MarkedExtensions.AffineModels.ValuationRings
import AnabelianGeometry.ProPGrothendieckConjecture.HyperbolicCurves.SubPadicFields.TripodAutomorphisms.SixMaps
import AnabelianGeometry.ProPGrothendieckConjecture.MeasureValuedCocycles.Measures.PadicContinuity
import AnabelianGeometry.ProPGrothendieckConjecture.MarkedGroups.RamifiedTowerDefs
import AnabelianGeometry.ProPGrothendieckConjecture.MarkedExtensions.AffineModels.Part05
import AnabelianGeometry.ProPGrothendieckConjecture.MarkedExtensions.AffineModels.TameInertia
import AnabelianGeometry.ProPGrothendieckConjecture.NumberFieldCase.CoreData
import AnabelianGeometry.ProPGrothendieckConjecture.RestrictedRamification.CharacterExtension
import AnabelianGeometry.ProPGrothendieckConjecture.SurfaceGroupActions.OpenImageFamilies.CoverExtension

noncomputable section
namespace ProPGrothendieck.FourPuncturedLine.Z
open IntermediateField Multiplicative NumberField ProPGrothendieck.MeasureValuedCocycles ProPGrothendieck.CuspidalExtension Polynomial ProPGrothendieck.SurfaceActionWeightCriterion
theorem exists_lift_aut_fixing_transcendental {k K F : Type} [Field k] [CharZero k] [Field K] [Field F] [Algebra k K] [Algebra k F] [Algebra K F] [IsScalarTower k K F] [IsGalois k K] [IsAlgClosed F] {u : F}
    [Algebra.IsAlgebraic k⟮u⟯ F] (t : Transcendental k u) (σ : K ≃ₐ[k] K) : ∃ s : F ≃ₐ[k⟮u⟯] F, ∀ z, s (algebraMap K F z) = algebraMap K F (σ z) := by
  have := isGalois_of_isAlgClosed_of_charZero k⟮u⟯
  let f := IsScalarTower.toAlgHom k K F
  let e : K ≃ₐ[k] f.fieldRange := AlgEquiv.ofInjectiveField f
  have : IsGalois k f.fieldRange := IsGalois.of_algEquiv e
  obtain ⟨s, hs⟩ := FinitelyGeneratedFields.gh_surj f.fieldRange k⟮u⟯ (algebraicClosure_adjoin_transcendental_eq_bot t) (e.autCongr σ)
  refine ⟨s, fun z => ?_⟩
  have := restrictRestrictAlgEquivMapHom_apply _ k⟮u⟯ s (e z)
  rw [hs] at this
  refine this.symm.trans ?_
  show (e (σ (e.symm (e z)))).1 = _
  rw [e.symm_apply_apply]; rfl
end ProPGrothendieck.FourPuncturedLine.Z
