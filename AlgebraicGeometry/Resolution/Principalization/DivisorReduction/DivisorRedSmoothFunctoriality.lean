import Mathlib
import AlgebraicGeometry.Resolution.Blowup.BlowupProperties
import AlgebraicGeometry.Resolution.Derivations.IdealSheafOrder
import AlgebraicGeometry.Resolution.Derivations.OrderComap
import AlgebraicGeometry.Resolution.Principalization.AlgorithmSpec
import AlgebraicGeometry.Resolution.Principalization.DivisorReduction.DivisorRedBaseChange
import AlgebraicGeometry.Resolution.Principalization.DivisorReduction.DivisorRedStep
import AlgebraicGeometry.Resolution.Principalization.DivisorReduction.DivisorRedStepFacts
import AlgebraicGeometry.Resolution.Principalization.Seq.AmbientTower
import AlgebraicGeometry.Resolution.Principalization.Seq.MarkedSeq
import AlgebraicGeometry.Resolution.Principalization.Seq.MarkedTriple
import AlgebraicGeometry.Resolution.Principalization.Seq.SeqDimBoundProof
import AlgebraicGeometry.Resolution.Statement

universe u

open CategoryTheory AlgebraicGeometry

namespace Hironaka

namespace DivisorRedStep

theorem smooth_of_isPullback (X Y S S' : Scheme.{u}) (σ : S ⟶ X) (σ' : S' ⟶ Y) (φ : Y ⟶ X)
    (ψ : S' ⟶ S) (hpb : IsPullback σ' ψ φ σ) (hφ : AlgebraicGeometry.Smooth φ) :
    AlgebraicGeometry.Smooth ψ :=
  MorphismProperty.IsStableUnderBaseChange.of_isPullback
    (P := @AlgebraicGeometry.Smooth) hpb hφ

theorem coSupport_comap_of_smooth (T : MarkedTriple.{u}) (hV : T.Valid) (Y : Scheme.{u})
    (q : Y ⟶ Spec (CommRingCat.of T.base)) (h : Y ⟶ T.scheme) [AlgebraicGeometry.Smooth h]
    (_hq : h ≫ T.structMap = q) (m : ℕ) :
    coSupport (T.ideal.comap h) m = ⇑h ⁻¹' coSupport T.ideal m := by
  have : CharZero T.base := hV.charZero
  have : AlgebraicGeometry.Smooth T.structMap := hV.smooth
  exact Hironaka.coSupport_comap T.base T.structMap h T.ideal m

private theorem withBoundary_withBoundary (T : MarkedTriple.{u})
    (E F : List T.scheme.IdealSheafData) :
    (T.withBoundary E).withBoundary F = T.withBoundary F := rfl

private theorem valid_of_withBoundary_valid (S : MarkedTriple.{u})
    (E : List S.scheme.IdealSheafData) (hBE : MarkedTriple.BoundaryEquiv S.boundary E)
    (hV : (S.withBoundary E).Valid) : S.Valid := by
  have h1 : ((S.withBoundary E).withBoundary S.boundary).Valid :=
    MarkedTriple.validBoundaryReplacement _ _ hV hBE.symm
  rw [withBoundary_withBoundary, MarkedTriple.withBoundary_self] at h1
  exact h1

theorem valid_pullbackAlong_of_withBoundary_valid :
    ∀ (T : MarkedTriple.{u}) (Y : Scheme.{u}) (q : Y ⟶ Spec (CommRingCat.of T.base))
      (h : Y ⟶ T.scheme) (E' : List Y.IdealSheafData),
      MarkedTriple.BoundaryEquiv (T.pullbackAlong Y q h).boundary E' →
        ((T.pullbackAlong Y q h).withBoundary E').Valid → (T.pullbackAlong Y q h).Valid := by
  intro T Y q h E' hBE hV
  exact valid_of_withBoundary_valid (T.pullbackAlong Y q h) E' hBE hV

theorem preIdeal_comap_of_smooth_of_validBoundaryReplacement
    {hres : BlowupRestrictsToClosedSubscheme.{u}} {hno : BlowupOfNoetherianIsNoetherian.{u}}
    (hfacts : DivisorRedStepFacts hres hno)
    (hvbr : ∀ (T : MarkedTriple.{u}) (Y : Scheme.{u}) (q : Y ⟶ Spec (CommRingCat.of T.base))
      (h : Y ⟶ T.scheme) (E' : List Y.IdealSheafData),
      MarkedTriple.BoundaryEquiv (T.pullbackAlong Y q h).boundary E' →
        ((T.pullbackAlong Y q h).withBoundary E').Valid → (T.pullbackAlong Y q h).Valid) :
    ∀ (T : MarkedTriple.{u}), T.Valid →
      ∀ (Y : Scheme.{u}) (q : Y ⟶ Spec (CommRingCat.of T.base)) (h : Y ⟶ T.scheme)
        [AlgebraicGeometry.Smooth h], h ≫ T.structMap = q →
        ∀ (E' : List Y.IdealSheafData),
          MarkedTriple.BoundaryEquiv (T.pullbackAlong Y q h).boundary E' →
          ∀ (j : ℕ) (hj : j < T.boundary.length) (hjE : j < E'.length),
            List.take (j + 1) E' = List.take (j + 1) (T.pullbackAlong Y q h).boundary →
            ((T.pullbackAlong Y q h).withBoundary E').Valid →
              preIdeal ((T.pullbackAlong Y q h).withBoundary E') j hjE =
                (preIdeal T j hj).comap h := by
  intro T hV Y q h hsm hq E' hBE j hj hjE htake hV'
  have : AlgebraicGeometry.Smooth h := hsm
  have hj' : j < (T.pullbackAlong Y q h).boundary.length := by
    simpa [MarkedTriple.pullbackAlong_boundary] using hj
  have hVal : (T.pullbackAlong Y q h).Valid := hvbr T Y q h E' hBE hV'
  rw [preIdeal_withBoundary T j Y q h E' hjE hj' htake]
  exact hfacts.preIdeal_pullbackAlong T hV Y q h hq hVal j hj hj'

theorem preIdeal_comap_of_smooth {hres : BlowupRestrictsToClosedSubscheme.{u}}
    {hno : BlowupOfNoetherianIsNoetherian.{u}} (hfacts : DivisorRedStepFacts hres hno) :
    ∀ (T : MarkedTriple.{u}), T.Valid →
      ∀ (Y : Scheme.{u}) (q : Y ⟶ Spec (CommRingCat.of T.base)) (h : Y ⟶ T.scheme)
        [AlgebraicGeometry.Smooth h], h ≫ T.structMap = q →
        ∀ (E' : List Y.IdealSheafData),
          MarkedTriple.BoundaryEquiv (T.pullbackAlong Y q h).boundary E' →
          ∀ (j : ℕ) (hj : j < T.boundary.length) (hjE : j < E'.length),
            List.take (j + 1) E' = List.take (j + 1) (T.pullbackAlong Y q h).boundary →
            ((T.pullbackAlong Y q h).withBoundary E').Valid →
              preIdeal ((T.pullbackAlong Y q h).withBoundary E') j hjE =
                (preIdeal T j hj).comap h :=
  preIdeal_comap_of_smooth_of_validBoundaryReplacement hfacts
    valid_pullbackAlong_of_withBoundary_valid

end DivisorRedStep

end Hironaka
