import Mathlib
import AlgebraicGeometry.Resolution.Blowup.SeqRel
import AlgebraicGeometry.Resolution.Derivations.IdealSheafOrder
import AlgebraicGeometry.Resolution.Principalization.AlgorithmSpec
import AlgebraicGeometry.Resolution.Principalization.Certificates
import AlgebraicGeometry.Resolution.Principalization.Monomial.Monomial
import AlgebraicGeometry.Resolution.Principalization.Monomial.MonomialKey
import AlgebraicGeometry.Resolution.Principalization.PrincipalizationSpec
import AlgebraicGeometry.Resolution.Principalization.Seq.MarkedSeq
import AlgebraicGeometry.Resolution.Principalization.Seq.MarkedTriple
import AlgebraicGeometry.Resolution.Statement

universe u

open CategoryTheory AlgebraicGeometry

noncomputable section

namespace Hironaka

namespace MonomialStep

def IsMonomialNear {X : Scheme.{u}} (E : List X.IdealSheafData) (M : X.IdealSheafData)
    (x : ↥X) : Prop :=
  ∃ U : X.Opens, x ∈ U ∧ ∃ a : Fin E.length → ℕ,
    M.comap U.ι =
      (List.ofFn (fun i : Fin E.length => (E.get i).comap U.ι ^ a i)).foldr (· * ·) ⊤

structure IsLocallyMonomialTriple (T : MarkedTriple.{u}) : Prop where
  valid : T.Valid
  monomialNear : ∀ x ∈ coSupport T.ideal T.mult, IsMonomialNear T.boundary T.ideal x

structure IsMonomialSpecLocal (P : ℕ → Prop) (F : Principalization.{u}) : Prop where
  center_subset_boundaryLocus :
    ∀ (T : MarkedTriple.{u}), IsLocallyMonomialTriple T → P T.dim →
      ∀ i < (F T).length,
        (↑((F T).center i).support : Set ↥((F T).obj i)) ⊆
          MarkedBlowupSeq.boundaryLocus (F T) i
  cert :
    ∀ (T : MarkedTriple.{u}), IsLocallyMonomialTriple T → P T.dim →
      ∀ i < (F T).length,
        PrincCert ((F T).obj i) (MarkedBlowupSeq.stageMap (F T) i) ((F T).ideal i) T.mult
          (MarkedBlowupSeq.boundaryLocus (F T) i) ((F T).center i)
  base_change :
    ∀ (T : MarkedTriple.{u}), IsLocallyMonomialTriple T → P T.dim →
      ∀ (L : Type u) [Field L] [CharZero L] (f : T.base →+* L)
        (E' : List (T.baseChange L f).scheme.IdealSheafData),
        MarkedTriple.BoundaryEquiv (T.baseChange L f).boundary E' →
          IsLocallyMonomialTriple ((T.baseChange L f).withBoundary E') →
            P ((T.baseChange L f).withBoundary E').dim →
              IsPullbackSeq
                (Limits.pullback.fst T.structMap (specMapField T.base L f))
                (F ((T.baseChange L f).withBoundary E')).toBlowupSeq (F T).toBlowupSeq
  base_change_strict :
    ∀ (T : MarkedTriple.{u}), IsLocallyMonomialTriple T → P T.dim →
      ∀ (L : Type u) [Field L] [CharZero L] (f : T.base →+* L)
        (E' : List (T.baseChange L f).scheme.IdealSheafData),
        MarkedTriple.BoundaryEquiv (T.baseChange L f).boundary E' →
          IsLocallyMonomialTriple ((T.baseChange L f).withBoundary E') →
            P ((T.baseChange L f).withBoundary E').dim →
              IsStrictPullbackSeq
                (Limits.pullback.fst T.structMap (specMapField T.base L f))
                (F ((T.baseChange L f).withBoundary E')).toBlowupSeq (F T).toBlowupSeq
  center_eq :
    ∀ (T : MarkedTriple.{u}), IsLocallyMonomialTriple T → P T.dim →
      ∀ i < (F T).length,
        (F T).center i = centerIdeal ((F T).ideal i) T.mult ((F T).boundary i)
  minLevel_ne_zero :
    ∀ (T : MarkedTriple.{u}), IsLocallyMonomialTriple T → P T.dim →
      ∀ i < (F T).length, minLevel ((F T).ideal i) T.mult ((F T).boundary i) ≠ 0
  key_le :
    ∀ (T : MarkedTriple.{u}), IsLocallyMonomialTriple T → P T.dim →
      ∀ t, t + 1 < (F T).length →
        (key ((F T).ideal t) T.mult ((F T).boundary t)).Le
          (key ((F T).ideal (t + 1)) T.mult ((F T).boundary (t + 1)))
  monomial_near :
    ∀ (T : MarkedTriple.{u}), IsLocallyMonomialTriple T → P T.dim →
      ∀ i ≤ (F T).length, ∀ x ∈ coSupport ((F T).ideal i) T.mult,
        IsMonomialNear ((F T).boundary i) ((F T).ideal i) x
  center_nonempty :
    ∀ (T : MarkedTriple.{u}), IsLocallyMonomialTriple T → P T.dim →
      ∀ i < (F T).length, (↑((F T).center i).support : Set ↥((F T).obj i)).Nonempty
  resolves :
    ∀ (T : MarkedTriple.{u}), IsLocallyMonomialTriple T → P T.dim →
      MarkedBlowupSeq.Resolves (F T)
  smooth_pullback :
    ∀ (T : MarkedTriple.{u}), IsLocallyMonomialTriple T → P T.dim →
      ∀ (Y : Scheme.{u}) (q : Y ⟶ Spec (CommRingCat.of T.base)) (h : Y ⟶ T.scheme)
        [AlgebraicGeometry.Smooth h], h ≫ T.structMap = q →
        ∀ (E' : List Y.IdealSheafData),
          MarkedTriple.BoundaryEquiv (T.pullbackAlong Y q h).boundary E' →
            IsLocallyMonomialTriple ((T.pullbackAlong Y q h).withBoundary E') →
              P ((T.pullbackAlong Y q h).withBoundary E').dim →
                IsPullbackSeq h
                  (F ((T.pullbackAlong Y q h).withBoundary E')).toBlowupSeq (F T).toBlowupSeq
  smooth_pullback_strict :
    ∀ (T : MarkedTriple.{u}), IsLocallyMonomialTriple T → P T.dim →
      ∀ (Y : Scheme.{u}) (q : Y ⟶ Spec (CommRingCat.of T.base)) (h : Y ⟶ T.scheme)
        [AlgebraicGeometry.Smooth h] [AlgebraicGeometry.Surjective h], h ≫ T.structMap = q →
        ∀ (E' : List Y.IdealSheafData),
          MarkedTriple.BoundaryEquiv (T.pullbackAlong Y q h).boundary E' →
            IsLocallyMonomialTriple ((T.pullbackAlong Y q h).withBoundary E') →
              P ((T.pullbackAlong Y q h).withBoundary E').dim →
                IsStrictPullbackSeq h
                  (F ((T.pullbackAlong Y q h).withBoundary E')).toBlowupSeq (F T).toBlowupSeq
  trivial_of_coSupport_empty :
    ∀ (T : MarkedTriple.{u}), IsLocallyMonomialTriple T → P T.dim →
      coSupport T.ideal T.mult = ∅ → (F T).length = 0

end MonomialStep

end Hironaka

end
